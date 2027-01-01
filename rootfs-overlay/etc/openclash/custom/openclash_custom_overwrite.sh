#!/bin/sh
. /usr/share/openclash/ruby.sh
. /usr/share/openclash/log.sh
. /lib/functions.sh

# Executed automatically by /etc/init.d/openclash during YAML generation.
# Ensures Fake-IP mode always uses directly-reachable domestic DoH/UDP DNS for
# non-FakeIP and Direct-mode lookups, preventing GFW DNS blackholes when switching
# between Rule, Global, and Direct modes on cellular WAN.

CONFIG_FILE="$1"
en_mode="$(uci -q get openclash.config.en_mode || echo fake-ip)"

case "$en_mode" in
   fake-ip*)
      LOG_TIP "Applying U60 Fake-IP Multi-Mode DNS & Dual-Stack PCDN Safeguards..."
      ruby_edit "$CONFIG_FILE" "['dns']['respect-rules']" "false"
      ruby_edit "$CONFIG_FILE" "['dns']['default-nameserver']" "['223.5.5.5', '119.29.29.29', '2400:3200::1']"
      ruby_edit "$CONFIG_FILE" "['dns']['direct-nameserver']" "['https://dns.alidns.com/dns-query', 'https://doh.pub/dns-query', '223.5.5.5', '119.29.29.29']"
      ruby_edit "$CONFIG_FILE" "['dns']['nameserver']" "['https://dns.alidns.com/dns-query', 'https://doh.pub/dns-query', '223.5.5.5', '119.29.29.29']"
      filter_mode="$(uci -q get openclash.config.fakeip_filter_mode || echo blacklist)"
      if [ "$filter_mode" != "whitelist" ]; then
         # Return real CN IPs for domestic speedtest/carrier domains so they take the zero-copy
         # kernel NAT @china_ip_route fastpath instead of Fake-IP TPROXY (prevents uplink jitter).
         ruby_arr_insert_arr "$CONFIG_FILE" "['dns']['fake-ip-filter']" "'99999'" \
            "['+.caict.ac.cn', '+.cnspeedtest.cn', '+.cnspeed.cn', '+.speedtest.cn', '+.10086.cn', '+.10010.com', '+.189.cn', '+.wo.cn', '+.chinamobile.com', '+.chinaunicom.cn', '+.chinatelecom.cn']"
      fi
      sed -i '/^[[:space:]]*fake-ip-range6:/d' "$CONFIG_FILE"
      ;;
esac

SPLIT_DNS_CONF="/etc/u60-split-dns.conf"
if [ -r "$SPLIT_DNS_CONF" ] && command -v ruby >/dev/null 2>&1; then
   ruby -ryaml - "$CONFIG_FILE" "$SPLIT_DNS_CONF" "$en_mode" <<'RB' || true
cfg_path, dns_path, en_mode = ARGV
exit 0 unless cfg_path && File.file?(cfg_path) && File.readable?(dns_path)

rules = []
File.foreach(dns_path) do |line|
   s = line.strip
   next if s.empty? || s.start_with?('#')
   en, dom, ip = s.split('|', 3)
   next unless en == '1' && dom && ip
   dom = dom.strip.downcase.sub(/^[*+]\./, '').sub(/^\.+/, '').sub(/\.+$/, '')
   ip = ip.strip
   next unless dom.match?(/^[a-z0-9.-]+$/) && dom.length >= 2 && dom.length <= 63 && !dom.include?('..')
   next unless ip.match?(/^\d{1,3}(\.\d{1,3}){3}$/)
   octs = ip.split('.').map(&:to_i)
   next unless octs.all? { |o| o >= 0 && o <= 255 } && octs[0] != 0 && octs[0] != 127
   rules << [dom, ip]
end
exit 0 if rules.empty?

cfg = YAML.load_file(cfg_path)
exit 0 unless cfg.is_a?(Hash)
cfg['dns'] = {} unless cfg['dns'].is_a?(Hash)
policy = cfg['dns']['nameserver-policy']
policy = {} unless policy.is_a?(Hash)
rules.each do |dom, ip|
   policy[dom] = [ip]
   policy["+.#{dom}"] = [ip]
end
cfg['dns']['nameserver-policy'] = policy

if en_mode.to_s.start_with?('fake-ip')
   filt = cfg['dns']['fake-ip-filter']
   filt = [] unless filt.is_a?(Array)
   rules.each do |dom, _|
      filt << dom unless filt.include?(dom)
      wild = "+.#{dom}"
      filt << wild unless filt.include?(wild)
   end
   cfg['dns']['fake-ip-filter'] = filt
end

tmp = "#{cfg_path}.u60tmp"
File.open(tmp, 'w') { |f| f.write(YAML.dump(cfg)) }
File.chmod(File.stat(cfg_path).mode & 0777, tmp)
File.rename(tmp, cfg_path)
RB
fi

exit 0
