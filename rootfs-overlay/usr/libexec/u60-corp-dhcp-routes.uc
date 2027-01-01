#!/usr/bin/ucode
// Lossless + budget-bounded IPv4 CIDR aggregator for DHCP Option 121/249 (RFC 3442)
// Usage: u60-corp-dhcp-routes.uc <lan_ip> <lan_cidr> [max_bytes] < cidrs.txt
import { stdin } from 'fs';

function parse_v4_int(s) {
	let p = split(s, '.');
	if (length(p) != 4) return null;
	let v = 0;
	for (let i = 0; i < 4; i++) {
		if (!match(p[i], /^[0-9]+$/)) return null;
		let o = int(p[i]);
		if (o < 0 || o > 255) return null;
		if (length(p[i]) > 1 && substr(p[i], 0, 1) == '0') return null;
		v = v * 256 + o;
	}
	return v;
}

function int_to_v4(v) {
	let a = int(v / 16777216) % 256;
	let b = int(v / 65536) % 256;
	let c = int(v / 256) % 256;
	let d = v % 256;
	return sprintf('%d.%d.%d.%d', a, b, c, d);
}

function pow2(n) {
	let r = 1;
	for (let i = 0; i < n; i++) r *= 2;
	return r;
}

function parse_cidr(raw) {
	raw = trim(raw);
	if (!length(raw)) return null;
	let sp = split(raw, '/');
	if (length(sp) > 2) return null;
	let ip_s = sp[0];
	let pfx = 32;
	if (length(sp) == 2) {
		let pfx_s = sp[1];
		if (!match(pfx_s, /^[0-9]+$/)) return null;
		pfx = int(pfx_s);
	}
	if (pfx < 1 || pfx > 32) return null;
	let addr = parse_v4_int(ip_s);
	if (addr == null) return null;
	let sz = pow2(32 - pfx);
	let start = int(addr / sz) * sz;
	let end = start + sz - 1;
	let first = int(start / 16777216) % 256;
	// Filter 0.0.0.0/*, 127.*, multicast/reserved >= 224.*
	if (first == 0 || first == 127 || first >= 224) return null;
	return { start: start, end: end, pfx: pfx, sz: sz };
}

function overlaps(a, b) {
	return a.start <= b.end && b.start <= a.end;
}

function range_to_cidrs(s, e) {
	let out = [];
	while (s <= e) {
		let max_pfx = 32;
		// Find largest aligned power-of-2 block starting at s
		let rem = e - s + 1;
		while (max_pfx > 1) {
			let next_sz = pow2(32 - (max_pfx - 1));
			if ((s % next_sz) != 0 || next_sz > rem) break;
			max_pfx--;
		}
		let sz = pow2(32 - max_pfx);
		push(out, { start: s, end: s + sz - 1, pfx: max_pfx, sz: sz });
		s += sz;
	}
	return out;
}

function wire_bytes_one(pfx) {
	return 1 + int((pfx + 7) / 8) + 4;
}

function total_wire_bytes(arr) {
	let sum = 0;
	for (let r in arr) sum += wire_bytes_one(r.pfx);
	return sum;
}

function covering_supernet(a, b) {
	let lo = a.start < b.start ? a.start : b.start;
	let hi = a.end > b.end ? a.end : b.end;
	for (let pfx = (a.pfx < b.pfx ? a.pfx : b.pfx) - 1; pfx >= 8; pfx--) {
		let sz = pow2(32 - pfx);
		let ns = int(lo / sz) * sz;
		let ne = ns + sz - 1;
		if (ns <= lo && ne >= hi)
			return { start: ns, end: ne, pfx: pfx, sz: sz };
	}
	return null;
}

let lan_ip = ARGV[0] || '192.168.0.1';
let lan_cidr_s = ARGV[1] || '192.168.0.0/24';
let max_bytes = int(ARGV[2] || '248');
if (max_bytes < 16) max_bytes = 16;

let lan_blk = parse_cidr(lan_cidr_s) || parse_cidr('192.168.0.0/24');

// Safe RFC1918 + CGNAT parent blocks for Stage 2 rollup
let safe_parents = [
	parse_cidr('10.0.0.0/8'),
	parse_cidr('172.16.0.0/12'),
	parse_cidr('192.168.0.0/16'),
	parse_cidr('100.64.0.0/10'),
];

function in_same_safe_parent(a, b) {
	for (let p in safe_parents) {
		if (a.start >= p.start && a.end <= p.end && b.start >= p.start && b.end <= p.end)
			return p;
	}
	return null;
}

let intervals = [];
while (true) {
	let line = stdin.read('line');
	if (line == null) break;
	let tok = split(trim(line), /[ \t]+/)[0];
	if (!tok) continue;
	let blk = parse_cidr(tok);
	if (!blk) continue;
	if (overlaps(blk, lan_blk)) continue;
	push(intervals, blk);
}

// Stage 1: Exact lossless merge + minimal CIDR decomposition
sort(intervals, function(a, b) {
	if (a.start != b.start) return a.start - b.start;
	return a.end - b.end;
});

let merged = [];
for (let it in intervals) {
	if (!length(merged)) {
		push(merged, { start: it.start, end: it.end });
	} else {
		let last = merged[length(merged) - 1];
		if (it.start <= last.end + 1) {
			if (it.end > last.end) last.end = it.end;
		} else {
			push(merged, { start: it.start, end: it.end });
		}
	}
}

let cidrs = [];
for (let m in merged) {
	let parts = range_to_cidrs(m.start, m.end);
	for (let c in parts) push(cidrs, c);
}

// Stage 2: Budget-bounded safe supernet rollup
while (total_wire_bytes(cidrs) > max_bytes && length(cidrs) > 1) {
	let best_sup = null;
	let best_extra = null;

	for (let i = 0; i < length(cidrs) - 1; i++) {
		let a = cidrs[i];
		let b = cidrs[i + 1];
		let parent = in_same_safe_parent(a, b);
		if (!parent) continue;
		let sup = covering_supernet(a, b);
		if (!sup) continue;
		if (sup.start < parent.start || sup.end > parent.end) continue;
		if (overlaps(sup, lan_blk)) continue;

		// Calculate covered IP count under sup
		let cov = 0;
		let cnt = 0;
		for (let c in cidrs) {
			if (c.start >= sup.start && c.end <= sup.end) {
				cov += c.sz;
				cnt++;
			}
		}
		if (cnt < 2) continue;
		let extra = sup.sz - cov;
		if (best_extra == null || extra < best_extra) {
			best_extra = extra;
			best_sup = sup;
		}
	}

	if (!best_sup) break;

	let next = [];
	let inserted = false;
	for (let c in cidrs) {
		if (c.start >= best_sup.start && c.end <= best_sup.end) {
			if (!inserted) {
				push(next, best_sup);
				inserted = true;
			}
		} else {
			push(next, c);
		}
	}
	cidrs = next;
}

// Final guard if still > max_bytes
let final_cidrs = [];
let used = 0;
for (let c in cidrs) {
	let wb = wire_bytes_one(c.pfx);
	if (used + wb > max_bytes) continue;
	push(final_cidrs, c);
	used += wb;
}

let parts = [];
for (let c in final_cidrs) {
	push(parts, sprintf('%s/%d,%s', int_to_v4(c.start), c.pfx, lan_ip));
}
printf('%d %d\n', length(final_cidrs), used);
printf('%s\n', join(',', parts));
