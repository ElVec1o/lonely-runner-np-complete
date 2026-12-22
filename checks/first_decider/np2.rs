// D050_np_fable: exact checks. i128 with checked arithmetic everywhere (overflow aborts).
// modes: lemma | selftest | red K p q strict tvar nosum pad a1 a2 ...
use std::env;
type I = i128;
fn mu(a: I, b: I) -> I { a.checked_mul(b).expect("OVERFLOW mul") }
fn ad(a: I, b: I) -> I { a.checked_add(b).expect("OVERFLOW add") }
fn gcd(a: I, b: I) -> I { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn fdiv(a: I, b: I) -> I { let q = a / b; if (a % b != 0) && ((a < 0) != (b < 0)) { q - 1 } else { q } }
fn cdiv(a: I, b: I) -> I { -fdiv(-a, b) }
fn pw(g: I, k: u32) -> I { let mut r = 1; for _ in 0..k { r = mu(r, g); } r }

// ---------- lemma mode: chain set on a complete grid ----------
// S_k = {x: ||j g^i x|| >= delta, j<=K, i<=k}; predicted = U_a (a/M + I(a)/g^k) (+ exceptional b/(M+1) if k=0 and eps = 1/(M(M+1)))
// variant 0 = true prediction, 1 = j1/j2 swapped (control), 2 = exceptional points omitted (control)
fn lemma_case(kk: I, p: I, q: I, k: u32, g: I, variant: u32) -> (u64, u64, u64) {
    let m = kk + 1;
    let mut l: I = 1; for j in 1..=kk { l = l / gcd(l, j) * j; }
    let gk = pw(g, k);
    let d = mu(mu(mu(2 * m, q), l), gk); // grid; all endpoints of both sets lie on the grid d/2
    let dn = q - p * m; let dd = m * q; // delta = dn/dd
    assert!(dn > 0);
    let emax = p * m * (m + 1) == q;
    let units: Vec<I> = (1..m).filter(|a| gcd(*a, m) == 1).collect();
    let inv = |a: I| -> I { (1..m).find(|j| (j * a) % m == 1 % m).unwrap() };
    let (mut mism, mut inset, mut tot) = (0u64, 0u64, 0u64);
    let mut n: I = 0;
    while n < d {
        // actual
        let mut act = true;
        let mut gi: I = 1;
        'o: for _i in 0..=k {
            for j in 1..=kk {
                let r = mu(mu(j, gi) % d, n) % d;
                let dist = if r < d - r { r } else { d - r };
                if mu(dist, dd) < mu(dn, d) { act = false; break 'o; }
            }
            gi = mu(gi, g);
        }
        // predicted
        let mut pred = false;
        for &a in &units {
            let mut y = (n - a * (d / m)).rem_euclid(d);
            if y > d / 2 { y -= d; }
            let (mut j1, mut j2) = (inv(a), m - inv(a));
            if variant == 1 { std::mem::swap(&mut j1, &mut j2); }
            // -p/(q j1 gk) <= y/d <= p/(q j2 gk)
            if mu(mu(mu(y, q), j1), gk) >= -mu(p, d) && mu(mu(mu(y, q), j2), gk) <= mu(p, d) { pred = true; break; }
        }
        if !pred && k == 0 && emax && variant != 2 {
            if mu(n, m + 1) % d == 0 { let b = mu(n, m + 1) / d; if gcd(b, m + 1) == 1 { pred = true; } }
        }
        if act != pred { mism += 1; }
        if act { inset += 1; }
        tot += 1; n += 1;
    }
    (mism, inset, tot)
}
fn lemma(kmin: I, kmax: I, cap: I) {
    println!("K p q k g variant mismatches inset gridpoints verdict");
    let mut bad = 0;
    for kk in kmin..=kmax {
        let m = kk + 1; let e = m * (m + 1);
        let eps: Vec<(I, I, &str)> = vec![(1, e, "emax"), (9, 10 * e, "0.9emax"), (2, 3 * e, "2/3emax"), (1, 2 * e, "emax/2"), (1, 7 * e, "emax/7"), (11, 10 * e, "1.1emax(explore)"), (3, 2 * e, "1.5emax(explore)")];
        for (p0, q0, name) in eps {
            let gg = gcd(p0, q0); let (p, q) = (p0 / gg, q0 / gg);
            for k in 0..=3u32 {
                let mut l: I = 1; for j in 1..=kk { l = l / gcd(l, j) * j; }
                let size = 2 * m * q * l * pw(kk + 2, k);
                if size > cap { continue; }
                for variant in 0..3u32 {
                    if variant == 2 && !(k == 0 && name == "emax") { continue; }
                    let (mm, ins, tot) = lemma_case(kk, p, q, k, kk + 2, variant);
                    let explore = name.contains("explore");
                    let verdict = if explore { "EXPLORE" } else if variant == 0 { if mm == 0 { "OK" } else { bad += 1; "FAIL" } }
                        else if variant == 1 { if kk >= 2 { if mm > 0 { "CONTROL-FLIPS" } else { bad += 1; "CONTROL-DID-NOT-FLIP" } } else { "control-n/a(K=1 symmetric)" } }
                        else { let phi = (1..=m + 1).filter(|b| gcd(*b, m + 1) == 1).count(); if phi > 2 { if mm > 0 { "CONTROL-FLIPS" } else { bad += 1; "CONTROL-DID-NOT-FLIP" } } else { "control-n/a(phi(M+1)<=2:exceptional-points-are-endpoints)" } };
                    println!("{} {} {} {} {} {} {} {} {} {} {}", kk, p, q, k, kk + 2, variant, mm, ins, tot, name, verdict);
                }
            }
        }
        // control: wrong multiplier g = 2M+1 at emax (g*eps > 1/M): explore
        for k in 1..=2u32 {
            let mut l: I = 1; for j in 1..=kk { l = l / gcd(l, j) * j; }
            if 2 * m * e * l * pw(2 * m + 1, k) > cap { continue; }
            let (mm, ins, tot) = lemma_case(kk, 1, e, k, 2 * m + 1, 0);
            println!("{} {} {} {} {} 0 {} {} {} emax,g=2M+1 EXPLORE", kk, 1, e, k, 2 * m + 1, mm, ins, tot);
        }
    }
    println!("LEMMA SUMMARY bad={}", bad);
}

// ---------- exact decider (DFS interval refinement) ----------
struct Dec { vs: Vec<I>, p: I, q: I, strict: bool, nodes: u64 }
impl Dec {
    // is there t in [ln/ld, hn/hd] with ||t v|| >= p/q (or > if strict) for all v in vs[idx..]
    fn rec(&mut self, idx: usize, ln: I, ld: I, hn: I, hd: I) -> bool {
        if idx == self.vs.len() { return true; }
        self.nodes += 1;
        let v = self.vs[idx]; let (p, q) = (self.p, self.q);
        let vq = mu(v, q);
        // interval s: [(sq+p)/vq, (sq+q-p)/vq]
        let smin = cdiv(mu(ln, vq) - mu(q - p, ld), mu(ld, q));
        let smax = fdiv(mu(hn, vq) - mu(p, hd), mu(hd, q));
        let mut s = smin;
        while s <= smax {
            let an = ad(mu(s, q), p); let bn = ad(mu(s, q), q - p);
            // lo = max(l, an/vq), hi = min(h, bn/vq)
            let (mut lon, mut lod) = (ln, ld);
            if mu(an, ld) > mu(ln, vq) { lon = an; lod = vq; }
            let (mut hin, mut hid) = (hn, hd);
            if mu(bn, hd) < mu(hn, vq) { hin = bn; hid = vq; }
            let c1 = mu(lon, hid); let c2 = mu(hin, lod);
            let ok = if self.strict { c1 < c2 } else { c1 <= c2 };
            if ok { if self.rec(idx + 1, lon, lod, hin, hid) { return true; } } // endpoints are always fresh (s q + p)/(v q): no growth, no reduction needed
            s += 1;
        }
        false
    }
}
fn decide(vs: &Vec<I>, p: I, q: I, strict: bool) -> (bool, u64) {
    let mut d = Dec { vs: vs.clone(), p, q, strict, nodes: 0 };
    let r = d.rec(0, 0, 1, 1, 1);
    (r, d.nodes)
}
// independent brute force: closed: least good time is a left endpoint (s+delta)/v. strict: ML>delta iff some midpoint-type candidate:
// we test all t = c/(2*q*v*w)?? too heavy; strict brute: t ranges over k/(D), D = 2*q*lcm(V) grid points and midpoints.
fn brute(vs: &Vec<I>, p: I, q: I, strict: bool) -> bool {
    if !strict {
        for &v in vs { for s in 0..v {
            let tn = s * q + p; let td = v * q; let mut ok = true;
            for &w in vs { let r = (tn * w) % td; let dist = if r < td - r { r } else { td - r }; if dist < p * v { ok = false; break; } }
            if ok { return true; } } }
        false
    } else {
        let mut l: I = 1; for &v in vs { l = l / gcd(l, v) * v; }
        let d = 2 * q * l; // all endpoints on grid d/2; open set nonempty iff contains a grid point of d
        let mut n = 0; while n < d { let mut ok = true;
            for &w in vs { let r = (n * w) % d; let dist = if r < d - r { r } else { d - r }; if dist * q <= p * d { ok = false; break; } }
            if ok { return true; } n += 1; }
        false
    }
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } }
fn selftest() {
    let mut r = Rng(0x9E3779B97F4A7C15);
    let (mut n, mut mis, mut yes, mut misbroken) = (0, 0, 0, 0);
    for it in 0..6000 {
        let strict = it % 3 == 2;
        let cnt = 1 + (r.next() % 5) as usize;
        let vmax = if strict { 12 } else { 60 };
        let mut vs: Vec<I> = vec![];
        while vs.len() < cnt { let v = 1 + (r.next() % vmax) as I; if !vs.contains(&v) { vs.push(v); } }
        let q = 2 + (r.next() % 40) as I; let p = 1 + (r.next() % ((q as u64 + 1) / 2)) as I;
        if 2 * p > q { continue; }
        let a = decide(&vs, p, q, strict).0; let b = brute(&vs, p, q, strict);
        // broken control: decider run with the other strictness must disagree on some instances
        let c = decide(&vs, p, q, !strict).0;
        n += 1; if a != b { mis += 1; println!("MISMATCH {:?} {}/{} strict={}", vs, p, q, strict); }
        if c != b { misbroken += 1; }
        if b { yes += 1; }
    }
    // known values: ML({1..n}) = 1/(n+1)
    for nn in 1..=8 as I { let vs: Vec<I> = (1..=nn).collect();
        assert!(decide(&vs, 1, nn + 1, false).0); assert!(!decide(&vs, 1, nn + 1, true).0);
        assert!(!decide(&vs, nn + 2, (nn + 1) * (nn + 2) - 1, false).0); assert!(decide(&vs, nn + 2, (nn + 1) * (nn + 2) + 1, true).0); }
    println!("SELFTEST n={} yes={} mismatches={} control(wrong strictness) disagreements={} (must be >0); tight sets 1..8 ok", n, yes, mis, misbroken);
}

// ---------- the reduction of Section 4, any K>=1, eps=p/q in (0, 1/(M(M+1))] ----------
fn partition(a: &Vec<I>) -> bool { let m = a.len(); for mask in 0..(1u32 << m) { let mut s = 0; for i in 0..m { if mask >> i & 1 == 1 { s += a[i] } else { s -= a[i] } } if s == 0 { return true; } } false }
fn build(kk: I, p: I, q: I, a: &Vec<I>, tvar: bool, nosum: bool, pad: usize, verbose: bool) -> Vec<I> {
    let m = kk + 1; let g = kk + 2; let cnt = a.len();
    assert!(gcd(p, q) == 1 && p > 0 && mu(mu(p, m), m + 1) <= q, "eps not in (0,1/(M(M+1))]");
    let asum: I = a.iter().sum();
    let t = if tvar { mu(q, asum + 1) } else { asum + q };
    let mut fact: I = 1; for i in 1..=cnt as I { fact *= i; }
    let kappa = 2 * kk * (kk + 2) * (kk + 1) * fact;
    let ms: Vec<I> = (1..=cnt as I).map(|i| mu(mu(t, kappa), i) + 1).collect();
    let mut l: I = 1; for &x in &ms { l = mu(l, x); }
    let mmax = ms[cnt - 1];
    let block = |c: I, k: u32, out: &mut Vec<I>| { let mut gi: I = 1; for _ in 0..=k { for j in 1..=kk { out.push(mu(mu(c, j), gi)); } gi = mu(gi, g); } };
    let mut vs: Vec<I> = vec![]; let mut depths = vec![];
    let mut u = l;
    for i in (0..cnt).rev() {
        let mi = ms[i]; let ci = mu(m, l) / mi;
        // k_i: q g^k <= p M m_i < q g^(k+1)
        let mut k = 0u32; assert!(q <= mu(mu(p, m), mi)); while mu(q, pw(g, k + 1)) <= mu(mu(p, m), mi) { k += 1; }
        assert!(k >= 1, "bit depth 0");
        if tvar { assert!(mu(q, pw(g, k)) != mu(mu(p, m), mi)); }
        depths.push(k); block(ci, k, &mut vs);
        u = ad(u, mu(mu(a[i], mu(kappa, i as I + 1)), ci));
    }
    let mut ku = 0u32; while mu(q, pw(g, ku)) < mu(mu(2 * m, t), p) { ku += 1; }
    assert!(ku >= 1);
    if !nosum { block(u, ku, &mut vs); }
    let mut k0 = 0u32; while mu(q, pw(g, k0)) <= mu(mu(mu(p, p), kk * m * m * m), mmax) { k0 += 1; }
    block(l, k0, &mut vs);
    // padding: L*w, w coprime to M, w > K*g^k0 (new speeds)
    let mut w = mu(kk, pw(g, k0)) + 1; let mut added = 0;
    while added < pad { if gcd(w, m) == 1 { vs.push(mu(l, w)); added += 1; } w += 1; }
    let before = vs.len(); let mut srt = vs.clone(); srt.sort(); srt.dedup();
    if verbose { println!("  T={} kappa={} m_i={:?} L={} u={} depths(bits, from i=m down)={:?} k_u={} k_0={} |V|={} (distinct {}) maxV={}", t, kappa, ms, l, u, depths, ku, k0, before, srt.len(), srt[srt.len() - 1]); }
    // keep DFS order (bits, sum, clock, pad) but drop duplicates
    let mut seen = std::collections::HashSet::new(); vs.retain(|x| seen.insert(*x));
    vs
}

// ---------- gap reduction (Theorem G): YES => ML >= 1/M - eps, NO => ML < 1/M - eps', eps' = lambda*eps, 1 <= lambda < g ----------
// moduli m_i = T*kappa*s_i + 1 with consecutive s_i >= R, common bit depth k*. kappa is given (test constants); every inequality
// used in the proof is asserted directly, including pairwise coprimality.
fn build_gap(kk: I, p: I, q: I, p2: I, q2: I, kappa: I, a: &Vec<I>, nosum: bool) -> Vec<I> {
    let m = kk + 1; let g = kk + 2; let cnt = a.len() as I;
    let (mut ln, mut ld) = (mu(p2, q), mu(q2, p)); let gg = gcd(ln, ld); ln /= gg; ld /= gg; // lambda
    assert!(ln >= ld && ln < mu(g, ld), "need 1 <= lambda < g");
    if kk == 1 { assert!(4 * p2 < q2); } else { assert!(mu(mu(p2, m), m + 1) <= q2); }
    assert!(kappa % m == 0 && kappa >= 2 * g * g * kk);
    let asum: I = a.iter().sum(); let t = asum + q;
    let gl = mu(g, ld) - ln; // (g - lambda)*ld > 0
    let den = mu(mu(mu(p, m), t), kappa); // R(k) = g^k q / den
    let mut ks = 1u32; while mu(mu(pw(g, ks), q), gl) < mu(mu(2 * ln, cnt), den) { ks += 1; }
    let r0 = cdiv(mu(pw(g, ks), q), den);
    let ms: Vec<I> = (0..cnt).map(|i| mu(mu(t, kappa), r0 + i) + 1).collect();
    for i in 0..ms.len() { for j in 0..i { assert!(gcd(ms[i], ms[j]) == 1, "moduli not coprime"); } assert!(ms[i] % m == 1 % m); }
    let mut l: I = 1; for &x in &ms { l = mu(l, x); }
    let mut ku = 0u32; while mu(mu(ld, q), pw(g, ku)) < mu(mu(ln, p), mu(2 * m, t)) { ku += 1; }
    let mut k0 = 0u32;
    while !(mu(mu(ln, p), mu(6 * (m + 1) * m, t)) < mu(mu(ld, q), pw(g, k0)) && mu(mu(ln, p), 4 * kk * m * m) < mu(mu(gl, q), pw(g, k0))) { k0 += 1; }
    assert!(ku >= 1 && k0 >= 1);
    // asserted hypotheses
    let mut e1num: I = 0; // E_1 = e1num/(M T L)
    for i in 0..ms.len() {
        assert!(mu(mu(p, m), ms[i]) >= mu(q, pw(g, ks)), "(c) fails");
        assert!(ad(mu(mu(mu(ln, p), mu(m, ms[i])), pw(g, k0)), mu(mu(mu(kk * m * m, ln), p), pw(g, ks))) < mu(mu(mu(g, ld), q), pw(g, k0 + ks)), "(G2) fails");
        assert!(mu(ld, ms[i]) > mu(mu(2 * g, ln), mu(kk, asum)), "m_min bound fails");
        e1num = ad(e1num, mu(a[i], l / ms[i]));
    }
    assert!(mu(mu(mu(kk, e1num), q), pw(g, ku)) <= mu(mu(p, m), mu(t, l)), "K E_1 <= eta_u fails");
    let block = |c: I, k: u32, out: &mut Vec<I>| { let mut gi: I = 1; for _ in 0..=k { for j in 1..=kk { out.push(mu(mu(c, j), gi)); } gi = mu(gi, g); } };
    let mut vs: Vec<I> = vec![]; let mut u = l;
    for i in (0..ms.len()).rev() { let ci = mu(m, l) / ms[i]; block(ci, ks, &mut vs); u = ad(u, mu(mu(a[i], mu(kappa, r0 + i as I)), ci)); }
    if !nosum { block(u, ku, &mut vs); }
    block(l, k0, &mut vs);
    if !nosum { println!("  gap: lambda={}/{} T={} kappa={} k*={} s_1={} m_i={:?} k_u={} k_0={} |V|={} maxV={}", ln, ld, t, kappa, ks, r0, ms, ku, k0, vs.len(), vs.iter().max().unwrap()); }
    let mut seen = std::collections::HashSet::new(); vs.retain(|x| seen.insert(*x));
    vs
}
fn main() {
    let args: Vec<String> = env::args().collect();
    match args[1].as_str() {
        "lemma" => lemma(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap()),
        "selftest" => selftest(),
        "red" => {
            // red K p q a1 a2 ... : runs main (closed and strict, T=A+q), T-variant q(A+1) strict, control nosum, control pad
            let kk: I = args[2].parse().unwrap(); let p: I = args[3].parse().unwrap(); let q: I = args[4].parse().unwrap();
            let tv: bool = args[5] == "tvar";
            let a: Vec<I> = args[6..].iter().map(|s| s.parse().unwrap()).collect();
            let m = kk + 1; let dn = q - p * m; let dd = m * q; let gg = gcd(dn, dd); let (dp, dq) = (dn / gg, dd / gg);
            let truth = partition(&a);
            println!("INSTANCE K={} eps={}/{} delta={}/{} a={:?} partition={} tvar={}", kk, p, q, dp, dq, a, truth, tv);
            let vs = build(kk, p, q, &a, tv, false, 0, true);
            let (r, n1) = decide(&vs, dp, dq, false);
            let (rs, n2) = decide(&vs, dp, dq, true);
            let vs2 = build(kk, p, q, &a, tv, true, 0, false);
            let (rc, n3) = decide(&vs2, dp, dq, false);
            let vs3 = build(kk, p, q, &a, tv, false, 7, false);
            let (rp, n4) = decide(&vs3, dp, dq, false);
            let ok = r == truth && rp == truth && rc && (!tv || rs == truth);
            println!("RESULT K={} delta={}/{} a={:?} partition={} closed={} strict={} nosum_control={} padded7={} nodes={},{},{},{} {}", kk, dp, dq, a, truth, r, rs, rc, rp, n1, n2, n3, n4, if ok { "AGREE" } else { "DISAGREE" });
        }
        "gap" => {
            // gap K p q p2 q2 kappa a...
            let kk: I = args[2].parse().unwrap(); let p: I = args[3].parse().unwrap(); let q: I = args[4].parse().unwrap();
            let p2: I = args[5].parse().unwrap(); let q2: I = args[6].parse().unwrap(); let kappa: I = args[7].parse().unwrap();
            let a: Vec<I> = args[8..].iter().map(|s| s.parse().unwrap()).collect();
            let m = kk + 1; let fr = |p: I, q: I| { let dn = q - p * m; let dd = m * q; let gg = gcd(dn, dd); (dn / gg, dd / gg) };
            let (d1, e1) = fr(p, q); let (d2, e2) = fr(p2, q2);
            let truth = partition(&a);
            println!("GAPINSTANCE K={} delta={}/{} delta'={}/{} a={:?} partition={}", kk, d1, e1, d2, e2, a, truth);
            let vs = build_gap(kk, p, q, p2, q2, kappa, &a, false);
            let (hi, n1) = decide(&vs, d1, e1, false);
            let (his, _) = decide(&vs, d1, e1, true);
            let (lo, n2) = decide(&vs, d2, e2, false);
            let vs2 = build_gap(kk, p, q, p2, q2, kappa, &a, true);
            let (c, n3) = decide(&vs2, d1, e1, false);
            // exploratory: threshold well below delta' (eps'' = 2*g*eps, if < 1/M): may be YES even for NO instances
            let g = kk + 2; let (p3, q3) = (2 * g * p, q);
            let ex = if p3 * m < q3 { let (d3, e3) = fr(p3, q3); format!("{}", decide(&vs, d3, e3, false).0) } else { "n/a".to_string() };
            let ok = hi == truth && lo == truth && c;
            println!("GAPRESULT K={} delta={}/{} delta'={}/{} a={:?} partition={} at_delta={} strict_at_delta={} at_delta'={} nosum_control={} explore_at_2g_eps={} nodes={},{},{} {}", kk, d1, e1, d2, e2, a, truth, hi, his, lo, c, ex, n1, n2, n3, if ok { "AGREE" } else { "DISAGREE" });
        }
        _ => panic!("mode"),
    }
}
