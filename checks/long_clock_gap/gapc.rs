// gapc.rs -- Exact tests for the "long clock + layered exclusion" gap construction.
// All arithmetic is exact (i128, checked multiplication); no floating point in any decision.
use std::env;
type I = i128;
fn mul(a: I, b: I) -> I { a.checked_mul(b).expect("overflow") }
#[derive(Clone, Copy, Debug)]
struct Fr { n: I, d: I }
fn le(a: Fr, b: Fr) -> bool { mul(a.n, b.d) <= mul(b.n, a.d) }
fn fmax(a: Fr, b: Fr) -> Fr { if le(a, b) { b } else { a } }
fn fmin(a: Fr, b: Fr) -> Fr { if le(a, b) { a } else { b } }
fn gcd(a: I, b: I) -> I { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn modinv(a: I, m: I) -> I { // a^{-1} mod m
    let (mut r0, mut r1, mut s0, mut s1) = (m, ((a % m) + m) % m, 0i128, 1i128);
    while r1 != 0 { let q = r0 / r1; let t = r0 - q * r1; r0 = r1; r1 = t; let t = s0 - q * s1; s0 = s1; s1 = t; }
    assert!(r0 == 1, "not invertible"); ((s0 % m) + m) % m
}
fn crt(r1: I, m1: I, r2: I, m2: I) -> I { // x = r1 mod m1, r2 mod m2, in [0,m1 m2)
    let k = mul(((r2 - r1) % m2 + m2) % m2, modinv(m1, m2)) % m2; r1 + m1 * k
}
// intersect a list of closed intervals with {t : ||t w|| >= p/q}
fn isect(cur: &Vec<(Fr, Fr)>, w: I, p: I, q: I) -> Vec<(Fr, Fr)> {
    let mut out = Vec::new();
    for &(a, b) in cur {
        let k0 = mul(a.n, w).div_euclid(a.d); let k1 = mul(b.n, w).div_euclid(b.d);
        let mut k = k0;
        while k <= k1 {
            let lo = Fr { n: mul(k, q) + p, d: mul(w, q) }; let hi = Fr { n: mul(k + 1, q) - p, d: mul(w, q) };
            let (l2, h2) = (fmax(lo, a), fmin(hi, b));
            if le(l2, h2) { out.push((l2, h2)); }
            k += 1;
        }
    }
    out
}
struct Inst { l: I, clock: Vec<I>, others: Vec<I> }
impl Inst {
    fn all(&self) -> Vec<I> { let mut v: Vec<I> = self.clock.iter().map(|&j| j * self.l).collect(); v.extend(self.others.iter()); v.sort(); v.dedup(); v }
    // exact decision: exists t with ||t v|| >= p/q for all v ?  returns a witness t
    fn decide(&self, p: I, q: I) -> Option<Fr> {
        let mut cur = vec![(Fr { n: 0, d: 1 }, Fr { n: 1, d: 1 })];
        for &j in &self.clock { cur = isect(&cur, j, p, q); if cur.is_empty() { return None; } }
        for &(a, b) in &cur {
            for lift in 0..self.l {
                let t0 = Fr { n: a.n + mul(lift, a.d), d: mul(a.d, self.l) };
                let t1 = Fr { n: b.n + mul(lift, b.d), d: mul(b.d, self.l) };
                let mut lst = vec![(t0, t1)];
                for &w in &self.others { lst = isect(&lst, w, p, q); if lst.is_empty() { break; } }
                if !lst.is_empty() { return Some(lst[0].0); }
            }
        }
        None
    }
    fn check(&self, t: Fr, p: I, q: I) -> bool { // independent verification of a witness
        for v in self.all() { let r = mul(t.n, v).rem_euclid(t.d); let dist = if 2 * r <= t.d { r } else { t.d - r };
            if mul(dist, q) < mul(p, t.d) { return false; } }
        true
    }
    // exact ML: the largest fraction with denominator <= dmax at which decide is true (Stern-Brocot with galloping)
    fn ml(&self, dmax: I) -> (I, I, u32) {
        let (mut a, mut b, mut c, mut d) = (0i128, 1i128, 1i128, 1i128); // a/b true, c/d false
        let mut calls = 0u32;
        loop {
            if b + d > dmax { return (a, b, calls); }
            calls += 1;
            let t = self.decide(a + c, b + d).is_some();
            // gallop: if t, move lo towards hi: lo_k = (a + k c)/(b + k d); else hi_k = (k a + c)/(k b + d)
            let mut k: I = 1; let mut kok: I = 1; let mut kbad: I = 0;
            loop {
                let k2 = k * 2;
                let (n2, d2) = if t { (a + k2 * c, b + k2 * d) } else { (k2 * a + c, k2 * b + d) };
                if d2 > dmax { kbad = k2; break; }
                calls += 1;
                if self.decide(n2, d2).is_some() == t { k = k2; kok = k2; } else { kbad = k2; break; }
            }
            while kbad - kok > 1 {
                let km = (kok + kbad) / 2;
                let (n2, d2) = if t { (a + km * c, b + km * d) } else { (km * a + c, km * b + d) };
                if d2 > dmax { kbad = km; continue; }
                calls += 1;
                if self.decide(n2, d2).is_some() == t { kok = km; } else { kbad = km; }
            }
            if t { a += kok * c; b += kok * d; } else { c += kok * a; d += kok * b; }
        }
    }
}
#[derive(Clone)]
struct Par { cc: I, m: I, h: I, n: I, primes: Vec<I>, z: Vec<I>, x: Vec<(I, I)>, zmax: I, bprime: I, g: I, k: u32, refs: bool }
fn lcm_upto(k: I) -> I { let mut l = 1; for i in 1..=k { l = l / gcd(l, i) * i; } l }
fn build(p: &Par) -> Inst {
    let mut l = p.h; for &q in &p.primes { l *= q; }
    let lam = mul(mul(p.m, p.bprime), l);
    let mut clock = Vec::new();
    let mut gi: I = 1;
    for _ in 0..=p.k { for j in 1..=p.n { if j % p.m != 0 { clock.push(mul(gi, j)); } } gi = mul(gi, p.g); }
    clock.sort(); clock.dedup();
    let mut others = Vec::new();
    for &q in &p.z { others.push(lam / q); }
    for &(r, q) in &p.x { for z in 1..=p.zmax {
        let c = crt(z % p.h, p.h, mul(z, modinv(r, q)) % q, q); assert!(c >= 1);
        assert!(mul(c, lam) % mul(p.h, q) == 0); others.push(mul(c, lam) / mul(p.h, q)); } }
    if p.refs { let mut c = (p.h + p.m - 1) / p.m; while c <= (p.h - 1) / 2 { others.push(mul(c, lam) / p.h); c += 1; } }
    Inst { l, clock, others }
}
fn has_solution(p: &Par) -> bool {
    let mut q: I = 1; for &pp in &p.primes { q *= pp; }
    (0..q).any(|x| p.z.iter().all(|&pp| x % pp != 0) && p.x.iter().all(|&(r, m)| (x - r).rem_euclid(m) != 0))
}
fn report(name: &str, p: &Par, exact: bool) {
    let inst = build(p); let v = inst.all(); let n = v.len(); let vmax = *v.last().unwrap();
    let sol = has_solution(p);
    let d1 = inst.decide(1, p.m); let d2 = inst.decide(1, p.cc * p.m);
    if let Some(t) = d1 { assert!(inst.check(t, 1, p.m)); }
    if let Some(t) = d2 { assert!(inst.check(t, 1, p.cc * p.m)); }
    print!("{:<34} n={:<5} maxV={:<12} system_solvable={:<5} ML>=1/M:{:<5} ML>=1/(CM):{:<5}", name, n, vmax, sol, d1.is_some(), d2.is_some());
    if exact { let (a, b, calls) = inst.ml(2 * vmax); 
        // certify: true at a/b, false at the next candidate value (a*2vmax+1)/(b*2vmax) is not needed: Stern-Brocot neighbour logic
        assert!(inst.decide(a, b).is_some());
        print!(" ML={}/{} (M*ML={:.4}, calls={})", a, b, (p.m as f64) * (a as f64) / (b as f64), calls); }
    println!();
}
fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("small");
    let exact = args.get(2).map(|s| s == "exact").unwrap_or(false);
    if mode == "small" {
        // C=2: b<=3, B'=6, zmax=4, primes >4: 5,7; M=8; h prime >= 4C(2C+1)M=320 -> 331; N=2CM B'=192
        let base = Par { cc: 2, m: 8, h: 331, n: 192, primes: vec![5], z: vec![5], x: vec![], zmax: 4, bprime: 6, g: 1, k: 0, refs: true };
        let mut yes = base.clone(); yes.x = vec![(2, 5), (3, 5)];
        let mut no = base.clone(); no.x = vec![(1, 5), (2, 5), (3, 5), (4, 5)];
        let mut yes7 = base.clone(); yes7.primes = vec![7]; yes7.z = vec![7]; yes7.x = vec![(1, 7), (3, 7), (4, 7), (6, 7)];
        let mut no7 = yes7.clone(); no7.x = (1..=6).map(|r| (r, 7)).collect();
        println!("== theorem instances (C=2, M=8, h=331, N=192, B'=6) ==");
        report("YES p=5 X={2,3}", &yes, exact); report("NO  p=5 X={1,2,3,4}", &no, exact);
        report("YES p=7 X={1,3,4,6}", &yes7, exact); report("NO  p=7 X={1..6}", &no7, exact);
        println!("== chain clock (g=3,k=2,N=36) ==");
        let mut yc = yes.clone(); yc.g = 3; yc.k = 2; yc.n = 36; let mut nc = no.clone(); nc.g = 3; nc.k = 2; nc.n = 36;
        report("YES chain", &yc, exact); report("NO  chain", &nc, exact);
        println!("== controls on the NO instance (must NOT give ML<1/(CM)) ==");
        let mut c1 = no.clone(); c1.zmax = 1; report("ctl: only layer z=1", &c1, exact);
        let mut c2 = no.clone(); c2.zmax = 2; report("ctl: layers z<=2", &c2, exact);
        let mut c3 = no.clone(); c3.zmax = 3; report("ctl: layers z<=3", &c3, exact);
        let mut c4 = no.clone(); c4.refs = false; report("ctl: no reference speeds", &c4, exact);
        let mut c5 = no.clone(); c5.n = 7; report("ctl: short clock N=M-1", &c5, exact);
        let mut c6 = no.clone(); c6.x = vec![(1, 5), (2, 5), (3, 5)]; report("ctl: one exclusion removed (=YES)", &c6, exact);
    } else if mode == "c3" {
        // C=3: b<=5, B'=60, zmax=6, prime 7, M=8, h prime >= 4*3*7*8=672 -> 673, chain clock g=3: N=max(2CM,4*25)=100, 3^k>=2CM B'/N=28.8 -> k=4
        let base = Par { cc: 3, m: 8, h: 673, n: 100, primes: vec![7], z: vec![7], x: vec![], zmax: 6, bprime: 60, g: 3, k: 4, refs: true };
        let mut yes = base.clone(); yes.x = vec![(2, 7), (3, 7), (4, 7), (5, 7)];
        let mut no = base.clone(); no.x = (1..=6).map(|r| (r, 7)).collect();
        println!("== C=3, M=8, h=673, chain clock g=3 k=4 N=100, B'=60 ==");
        report("YES p=7", &yes, exact); report("NO  p=7", &no, exact);
        let mut c1 = no.clone(); c1.zmax = 4; report("ctl: layers z<=4", &c1, exact);
        let mut c2 = no.clone(); c2.zmax = 1; report("ctl: only layer z=1", &c2, exact);
    } else if mode == "joint" {
        // two primes with a joint constraint: C=2, primes 5,7, q=35 <= M-1 -> M=64 (power of 2), h prime >= 40*64=2560 -> 2579
        // chain clock: N=max(2CM,36)=256, 3^k >= 2CM B'/N = 6 -> k=2
        let base = Par { cc: 2, m: 64, h: 2579, n: 256, primes: vec![5, 7], z: vec![5, 7], x: vec![], zmax: 4, bprime: 6, g: 3, k: 2, refs: true };
        let mut x0: Vec<(I, I)> = vec![(3, 5), (4, 5)]; for r in 3..=6 { x0.push((r, 7)); } // residues in {1,2} mod 5 and mod 7
        let cl = |a: I, b: I| -> (I, I) { (crt(a, 5, b, 7), 35) };
        let mut yes = base.clone(); yes.x = x0.clone(); yes.x.extend(vec![cl(1, 1), cl(1, 2), cl(2, 1)]); // only (2,2) left
        let mut no = base.clone(); no.x = x0.clone(); no.x.extend(vec![cl(1, 1), cl(1, 2), cl(2, 1), cl(2, 2)]);
        println!("== joint constraints mod 35 (C=2, M=64, h=2579, chain clock) ==");
        report("YES (2,2) allowed", &yes, false); report("NO  all four excluded", &no, false);
        let mut c1 = no.clone(); c1.zmax = 1; report("ctl: only layer z=1", &c1, false);
    }
}
