// dp.rs: exact tests of the three-valued (DP) construction.
// Exact integer arithmetic only (i128 with checked multiplication; a failed check panics).
// Decider A (interval sweep): valid for every set V that contains L*{1..K}; it computes exactly the
//   closed set F = {t in [0,1): ||t v|| >= delta for all v} and reports EMPTY / POINTS / INTERVAL.
//   It uses no lemma of the paper: only that t feasible implies y = tL mod 1 feasible for {1..K}.
// Decider B (candidate enumeration, Section 2 of the paper): independent cross-check on small instances.
use std::env;
type I = i128;

fn mul(a: I, b: I) -> I { a.checked_mul(b).expect("i128 overflow") }
fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }
fn is_prime(n: u64) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }

#[derive(Clone, Copy, Debug)]
struct Fr { n: I, d: I }
fn le(a: Fr, b: Fr) -> bool { mul(a.n, b.d) <= mul(b.n, a.d) }
fn lt(a: Fr, b: Fr) -> bool { mul(a.n, b.d) < mul(b.n, a.d) }

// remove the open arc (a,b) from a list of closed intervals
fn subtract(list: &mut Vec<(Fr, Fr)>, a: Fr, b: Fr) {
    let mut out = Vec::with_capacity(list.len() + 1);
    for &(lo, hi) in list.iter() {
        if le(b, lo) || le(hi, a) { out.push((lo, hi)); continue; }
        if le(lo, a) { out.push((lo, a)); }
        if le(b, hi) { out.push((b, hi)); }
    }
    *list = out;
}

#[derive(Clone)]
struct Inst { m: u64, l: u64, k: u64, others: Vec<u64>, beta: (u64, u64), name: String }

fn find_c(modulus: u64, conds: &[(u64, u64)]) -> u64 {
    for c in 1..modulus { if conds.iter().all(|&(md, r)| c % md == r % md) { return c; } }
    panic!("no CRT solution");
}

#[derive(Clone, Copy, PartialEq)]
enum Ctl { Full, NoSoft, OneSoft, NoCoupling, NoPin }

// M, mode prime pi, further primes, Z, X = pairs (r,q)
fn build(m: u64, pi: u64, primes: &[u64], z: &[u64], x: &[(u64, u64)], ctl: Ctl, name: &str) -> Inst {
    let h = m + 1; let p0 = 2 * m + 1; let k = m - 1;
    assert!(m >= 4 && is_prime(p0) && is_prime(pi) && 2 * pi <= m);
    let mut l: u64 = h * p0 * pi;
    for &p in primes { assert!(is_prime(p) && p != pi); l = l.checked_mul(p).unwrap(); }
    for &p in primes.iter().chain([pi].iter()) { assert!(gcd(p, h * m * p0) == 1, "prime {} divides hMp0", p); }
    let ml = m.checked_mul(l).unwrap();
    let mut v: Vec<u64> = Vec::new();
    // reference speeds
    let mut b = 2; while 2 * b < h { if gcd(b, h) == 1 { v.push(b * (ml / h)); } b += 1; }
    for ell in 2..h { if is_prime(ell) && h % ell == 0 { v.push(ml / ell); } }
    // Z
    for &p in z { assert!(p <= m); v.push(ml / p); }
    // X
    for &(r, q) in x {
        assert!(q >= 2 && q <= m - 1 && gcd(r, q) == 1 && l % q == 0, "bad pair ({},{})", r, q);
        let mut c = 0; for kk in 0..q { let cc = 1 + kk * h; if (cc % q) * (r % q) % q == 1 { c = cc; break; } }
        assert!(c > 0); v.push(c * (ml / (h * q)));
    }
    // pinning modulo p0: b = 3..M
    if ctl != Ctl::NoPin { for b in 3..=m { v.push(b * (ml / p0)); } }
    // coupling
    if ctl != Ctl::NoCoupling { let c = find_c(h * p0, &[(h, 1), (p0, p0 - 1)]); v.push(c * (ml / (h * p0))); }
    // soft pair
    let mm = h * p0 * pi;
    let c = find_c(mm, &[(h, pi % h), (p0, (2 * pi) % p0), (pi, 1)]);
    match ctl { Ctl::NoSoft => {}, Ctl::OneSoft => { v.push(c * (ml / mm)); }, _ => { v.push(c * (ml / mm)); v.push((mm - c) * (ml / mm)); } }
    v.sort(); v.dedup();
    let clock: Vec<u64> = (1..=k).map(|j| j * l).collect();
    v.retain(|s| !clock.contains(s));
    Inst { m, l, k, others: v, beta: (2 * m + 3, h * p0), name: name.to_string() }
}

// Decider A. returns (number of components, number of components of positive length)
fn sweep(inst: &Inst, p: u64, q: u64, threads: u64) -> (u64, u64) {
    let (p, q) = (p as I, q as I);
    let mut f: Vec<(Fr, Fr)> = vec![(Fr { n: 0, d: 1 }, Fr { n: 1, d: 1 })];
    for j in 1..=(inst.k as I) { for kk in 0..=j { subtract(&mut f, Fr { n: kk * q - p, d: j * q }, Fr { n: kk * q + p, d: j * q }); } }
    let l = inst.l as I;
    let chunk = (inst.l + threads - 1) / threads;
    let res: Vec<(u64, u64)> = std::thread::scope(|sc| {
        let mut hs = Vec::new();
        for th in 0..threads {
            let f = &f; let others = &inst.others;
            hs.push(sc.spawn(move || {
                let (mut ne, mut ni) = (0u64, 0u64);
                let k0 = (th * chunk) as I; let k1 = (((th + 1) * chunk).min(inst.l)) as I;
                let mut list: Vec<(Fr, Fr)> = Vec::new();
                for kk in k0..k1 {
                    for &(a, b) in f.iter() {
                        let lo = Fr { n: a.n + mul(kk, a.d), d: mul(a.d, l) };
                        let hi = Fr { n: b.n + mul(kk, b.d), d: mul(b.d, l) };
                        list.clear(); list.push((lo, hi));
                        for &v in others.iter() {
                            let v = v as I;
                            let c0 = mul(lo.n, v).div_euclid(lo.d); let c1 = mul(hi.n, v).div_euclid(hi.d) + 1;
                            for c in c0..=c1 { subtract(&mut list, Fr { n: mul(c, q) - p, d: mul(q, v) }, Fr { n: mul(c, q) + p, d: mul(q, v) }); }
                            if list.is_empty() { break; }
                        }
                        for &(x, y) in list.iter() { ne += 1; if lt(x, y) { ni += 1; } }
                    }
                }
                (ne, ni)
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    (res.iter().map(|r| r.0).sum(), res.iter().map(|r| r.1).sum())
}

// Decider B: is there t with ||t v|| >= p/q for all v?  candidates t = (s q + p)/(q v)
fn brute(inst: &Inst, p: u64, q: u64) -> bool {
    let mut all: Vec<u64> = (1..=inst.k).map(|j| j * inst.l).collect();
    all.extend(inst.others.iter().cloned());
    let (p, q) = (p as I, q as I);
    for &v in all.iter() {
        let v = v as I; let den = mul(q, v);
        for s in 0..v {
            let t = mul(s, q) + p; let mut ok = true;
            for &w in all.iter() { let r = mul(t, w as I).rem_euclid(den); if r < mul(p, v) || r > mul(q - p, v) { ok = false; break; } }
            if ok { return true; }
        }
    }
    false
}

fn verdict(inst: &Inst, threads: u64, do_brute: bool) -> String {
    let m = inst.m; let (bp, bq) = inst.beta;
    let top = sweep(inst, 1, m, threads);
    let bet = sweep(inst, bp, bq, threads);
    let v = if top.0 > 0 { "ML=1/M" } else if bet.1 > 0 { "beta<ML<1/M" } else if bet.0 > 0 { "ML=beta" } else { "ML<beta" };
    let mut s = format!("{:<34} M={:<3} n={:<4} maxV={:<12} top(comp,int)={:?} beta(comp,int)={:?} => {}", inst.name, m, inst.k as usize + inst.others.len(), (inst.k * inst.l).max(*inst.others.iter().max().unwrap()), top, bet, v);
    if do_brute {
        let maxv = (inst.k * inst.l).max(*inst.others.iter().max().unwrap());
        let b_top = brute(inst, 1, m); let b_beta = brute(inst, bp, bq);
        // ML is 1/2 or a/d with d <= 2 maxV, so ML > beta iff ML >= beta + 1/(4 maxV bq)
        let b_strict = brute(inst, 4 * maxv * bp + 1, 4 * maxv * bq);
        let bv = if b_top { "ML=1/M" } else if b_strict { "beta<ML<1/M" } else if b_beta { "ML=beta" } else { "ML<beta" };
        s.push_str(&format!(" | brute: {} {}", bv, if bv == v { "AGREE" } else { "MISMATCH" }));
    }
    s
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("tiny");
    let threads: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(4);
    let dom = |p: u64, lo: u64| -> Vec<(u64, u64)> { (lo..p).map(|r| (r, p)).collect() };
    if mode == "tiny" {
        // pi = 5 (mode), one variable prime 7 for Phi1; Phi2 has no variable: unsat = pair (1,5), sat = nothing
        for &m in &[11u64, 18, 23, 26, 33] {
            for (n1, s1) in [("S", true), ("U", false)] { for (n2, s2) in [("S", true), ("U", false)] {
                let mut x = dom(5, 2); x.extend(dom(7, 3)); x.push((1, 7)); if !s1 { x.push((2, 7)); } if !s2 { x.push((1, 5)); }
                let inst = build(m, 5, &[7], &[7], &x, Ctl::Full, &format!("tiny M={} Phi1={} Phi2={}", m, n1, n2));
                println!("{}  expected {}", verdict(&inst, threads, m <= 18), if s1 && s2 { "ML=1/M" } else if s1 { "ML=beta" } else { "ML<beta" });
            } }
            // controls on (S,U): each must NOT give ML=beta
            for (cn, ctl) in [("no-soft", Ctl::NoSoft), ("one-soft", Ctl::OneSoft), ("no-coupling", Ctl::NoCoupling), ("no-pin", Ctl::NoPin)] {
                let mut x = dom(5, 2); x.extend(dom(7, 3)); x.push((1, 7)); x.push((1, 5));
                let inst = build(m, 5, &[7], &[7], &x, ctl, &format!("CONTROL {} M={} (S,U)", cn, m));
                println!("{}  control (not expected to equal beta)", verdict(&inst, threads, m <= 11));
            }
        }
    } else if mode == "medium" {
        // M=36, pi=5, Phi2 on prime 7 (clauses coupled with the mode prime, modulus 35), Phi1 on prime 11
        let m = 36u64;
        for (n1, s1) in [("S", true), ("U", false)] { for (n2, s2) in [("S", true), ("U", false)] {
            let mut x = dom(5, 2); x.extend(dom(7, 3)); x.extend(dom(11, 3));
            x.push((1, 11)); if !s1 { x.push((2, 11)); }
            x.push((1, 35)); if !s2 { x.push((16, 35)); }
            let inst = build(m, 5, &[7, 11], &[7, 11], &x, Ctl::Full, &format!("medium M=36 Phi1={} Phi2={}", n1, n2));
            println!("{}  expected {}", verdict(&inst, threads, false), if s1 && s2 { "ML=1/M" } else if s1 { "ML=beta" } else { "ML<beta" });
        } }
        for (cn, ctl) in [("no-soft", Ctl::NoSoft), ("one-soft", Ctl::OneSoft), ("no-coupling", Ctl::NoCoupling)] {
            let mut x = dom(5, 2); x.extend(dom(7, 3)); x.extend(dom(11, 3)); x.push((1, 11)); x.push((1, 35)); x.push((16, 35));
            let inst = build(m, 5, &[7, 11], &[7, 11], &x, ctl, &format!("CONTROL {} M=36 (S,U)", cn));
            println!("{}  control (not expected to equal beta)", verdict(&inst, threads, false));
        }
    } else if mode == "loglog" {
        // bookkeeping for the primorial theorem: h = y#, phi(h)/(2h), omega(h); no ML decision
        let mut h: u128 = 1; let mut phi: u128 = 1; let mut om = 0;
        for y in 2..60u64 { if !is_prime(y) { continue; } h *= y as u128; phi *= (y - 1) as u128; om += 1;
            let ratio = phi as f64 / (2.0 * h as f64); let lly = (h as f64).ln().ln();
            println!("y={:<3} h=y#={:<24} omega={:<3} phi(h)/(2h)={:.5}  (phi/2h)*loglog(h)={:.4}", y, h, om, ratio, ratio * lly); }
    }
}
