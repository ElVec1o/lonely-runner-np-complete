// exact tests. Lines up to modinv copied unchanged from the earlier run (decider primitives).
// All arithmetic exact: i128 with checked operations; no floats in any decision.
use std::cmp::Ordering;
use std::env;
use std::collections::HashMap;
use std::cell::RefCell;
thread_local! { static CACHE: RefCell<HashMap<(Vec<i128>, i128, i128), Vec<(F, F)>>> = RefCell::new(HashMap::new()); }

fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn mul(a: i128, b: i128) -> i128 { a.checked_mul(b).expect("overflow mul") }
fn add(a: i128, b: i128) -> i128 { a.checked_add(b).expect("overflow add") }
fn sub(a: i128, b: i128) -> i128 { a.checked_sub(b).expect("overflow sub") }

#[derive(Clone, Copy, Debug)]
struct F { n: i128, d: i128 }
impl F {
    fn new(n: i128, d: i128) -> F { assert!(d != 0); let s = if d < 0 { -1 } else { 1 }; let g = gcd(n, d).max(1); F { n: s * n / g, d: s * d / g } }
    fn cmp(&self, o: &F) -> Ordering { mul(self.n, o.d).cmp(&mul(o.n, self.d)) }
    fn le(&self, o: &F) -> bool { self.cmp(o) != Ordering::Greater }
    fn lt(&self, o: &F) -> bool { self.cmp(o) == Ordering::Less }
    fn sub(&self, o: &F) -> F { F::new(sub(mul(self.n, o.d), mul(o.n, self.d)), mul(self.d, o.d)) }
    fn add(&self, o: &F) -> F { F::new(add(mul(self.n, o.d), mul(o.n, self.d)), mul(self.d, o.d)) }
}
fn fmax(a: F, b: F) -> F { if a.lt(&b) { b } else { a } }
fn fmin(a: F, b: F) -> F { if a.lt(&b) { a } else { b } }
fn floor_div(a: i128, b: i128) -> i128 { let q = a / b; if (a % b != 0) && ((a < 0) != (b < 0)) { q - 1 } else { q } }

// Closed feasible set {t in [0,1]: ||t v|| >= delta for all v}, delta = dp/dq in (0,1/2].
fn feasible(vs: &[i128], dp: i128, dq: i128) -> Vec<(F, F)> { feasible_from(vec![(F::new(0, 1), F::new(1, 1))], vs, dp, dq) }
fn feasible_from(start: Vec<(F, F)>, vs: &[i128], dp: i128, dq: i128) -> Vec<(F, F)> {
    // order matters only for speed: given order, duplicates removed (intersection is order-independent)
    let mut v2: Vec<i128> = Vec::new(); for &v in vs { if !v2.contains(&v) { v2.push(v); } }
    let mut cur = start;
    for &v in &v2 {
        let mut nxt = Vec::new();
        for &(lo, hi) in &cur {
            let k0 = floor_div(mul(lo.n, v), lo.d) - 1;
            let k1 = floor_div(mul(hi.n, v), hi.d) + 1;
            let mut k = k0;
            while k <= k1 {
                let a = F::new(add(mul(k, dq), dp), mul(v, dq));
                let b = F::new(sub(mul(add(k, 1), dq), dp), mul(v, dq));
                let l = fmax(a, lo); let h = fmin(b, hi);
                if l.le(&h) { nxt.push((l, h)); }
                k += 1;
            }
        }
        cur = nxt;
        if cur.is_empty() { break; }
        assert!(cur.len() < 3_000_000, "interval list too long");
    }
    cur
}
// Generic two-stage decider: speeds divisible by l are handled in the coordinate u = t*l
// (||t*(l*b)|| = ||u*b||), their feasible set in u is computed by refinement in ascending order,
// lifted to t in [0,1] (l copies), and then intersected with the remaining speeds.
fn feasible_lift(vs: &[i128], l: i128, dp: i128, dq: i128) -> Vec<(F, F)> {
    let mut base: Vec<i128> = vs.iter().filter(|&&v| v % l == 0).map(|&v| v / l).collect(); base.sort(); base.dedup();
    let rest: Vec<i128> = vs.iter().filter(|&&v| v % l != 0).cloned().collect();
    let key = (base.clone(), dp, dq);
    let cached = CACHE.with(|c| c.borrow().get(&key).cloned());
    let fb = match cached { Some(x) => x, None => { let x = feasible(&base, dp, dq); CACHE.with(|c| { let mut m = c.borrow_mut(); if m.len() > 64 { m.clear(); } m.insert(key, x.clone()); }); x } };
    let mut lifted = Vec::new();
    for j in 0..l { for &(lo, hi) in &fb { lifted.push((F::new(add(mul(j, lo.d), lo.n), mul(lo.d, l)), F::new(add(mul(j, hi.d), hi.n), mul(hi.d, l)))); } }
    let mut r2 = rest.clone(); r2.sort();
    feasible_from(lifted, &r2, dp, dq)
}

// f_V(t) exactly for t = k/s
fn fval(vs: &[i128], k: i128, s: i128) -> F {
    let mut best = F::new(1, 2);
    for &v in vs { let r = (mul(k, v)).rem_euclid(s); let m = r.min(s - r); let f = F::new(m, s); if f.lt(&best) { best = f; } }
    best
}
// brute ML over contact times k/(v+v'), independent of the decider
fn ml_brute(vs: &[i128]) -> (F, Vec<F>) {
    let mut best = F::new(0, 1); let mut arg: Vec<F> = Vec::new();
    for i in 0..vs.len() { for j in i..vs.len() {
        let s = vs[i] + vs[j];
        for k in 0..s { let f = fval(vs, k, s); match f.cmp(&best) {
            Ordering::Greater => { best = f; arg = vec![F::new(k, s)]; }
            Ordering::Equal => { arg.push(F::new(k, s)); }
            _ => {} } }
    } }
    let mut a2: Vec<F> = Vec::new();
    for x in arg { if !a2.iter().any(|y| y.cmp(&x) == Ordering::Equal) { a2.push(x); } }
    (best, a2)
}

fn is_prime(n: i128) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }
fn modinv(a: i128, m: i128) -> i128 { let a = a.rem_euclid(m); for x in 1..m { if (a * x) % m == 1 { return x; } } panic!("no inverse") }


// ======================= the earlier run additions =======================
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
           fn below(&mut self, n: u64) -> u64 { self.next() % n } }
fn lcm(a: i128, b: i128) -> i128 { mul(a / gcd(a, b), b) }
fn egcd(a: i128, b: i128) -> (i128, i128, i128) { if b == 0 { (a, 1, 0) } else { let (g, x, y) = egcd(b, a.rem_euclid(b)); (g, y, x - (a.div_euclid(b)) * y) } }
// combine x=r1 mod m1, x=r2 mod m2
fn crt(r1: i128, m1: i128, r2: i128, m2: i128) -> Option<(i128, i128)> {
    let g = gcd(m1, m2); if (r2 - r1).rem_euclid(g) != 0 { return None; }
    let l = lcm(m1, m2); let (_, x, _) = egcd(m1 / g, m2 / g);
    let k = ((r2 - r1) / g).rem_euclid(m2 / g) * x.rem_euclid(m2 / g) % (m2 / g);
    Some((add(r1, mul(m1, k)).rem_euclid(l), l))
}
type Cls = (i128, i128); // (rho, Q): forbids x = rho mod Q
fn sys_lcm(c: &[Cls]) -> i128 { c.iter().fold(1, |l, &(_, q)| lcm(l, q)) }
fn cov_brute(c: &[Cls]) -> bool { let m = sys_lcm(c); (0..m).any(|x| c.iter().all(|&(r, q)| x.rem_euclid(q) != r.rem_euclid(q))) } // true = uncovered x exists
// inclusion-exclusion count of uncovered residues mod M, DFS over compatible subsets
fn cov_ie(c: &[Cls]) -> bool {
    let m = sys_lcm(c);
    fn dfs(c: &[Cls], i: usize, r: i128, md: i128, sgn: i128, m: i128, acc: &mut i128) {
        if i == c.len() { *acc += sgn * (m / md); return; }
        dfs(c, i + 1, r, md, sgn, m, acc);
        if let Some((r2, m2)) = crt(r, md, c[i].0, c[i].1) { dfs(c, i + 1, r2, m2, -sgn, m, acc); }
    }
    let mut acc = 0; dfs(c, 0, 0, 1, 1, m, &mut acc); assert!(acc >= 0); acc > 0
}
fn primes_of(mut x: i128) -> Vec<i128> { let mut v = Vec::new(); let mut p = 2; while p * p <= x { if x % p == 0 { v.push(p); while x % p == 0 { x /= p; } } p += 1; } if x > 1 { v.push(x); } v }
// elimination + brute force over live primes (squarefree moduli). buggy=true: off-by-one elimination rule (control)
fn cov_elim(c: &[Cls], buggy: bool) -> (bool, usize, i128) {
    if c.iter().any(|&(_, q)| q == 1) { return (false, 0, 1); }
    let mut cur: Vec<Cls> = c.to_vec();
    loop {
        let mut ps: Vec<i128> = cur.iter().flat_map(|&(_, q)| primes_of(q)).collect(); ps.sort(); ps.dedup();
        let mut changed = false;
        for &p in &ps {
            let inv: Vec<&Cls> = cur.iter().filter(|&&(_, q)| q % p == 0).collect();
            let elim = if buggy { (inv.len() as i128) <= p } else {
                let mut used = vec![false; p as usize]; for &&(r, _) in &inv { used[r.rem_euclid(p) as usize] = true; } used.iter().any(|&u| !u) };
            if elim { cur.retain(|&(_, q)| q % p != 0); changed = true; break; }
        }
        if !changed { break; }
    }
    if cur.is_empty() { return (true, 0, 1); }
    let mut ps: Vec<i128> = cur.iter().flat_map(|&(_, q)| primes_of(q)).collect(); ps.sort(); ps.dedup();
    let space: i128 = ps.iter().product();
    // brute force over the product of live primes (= x mod space, since moduli squarefree)
    let ok = (0..space).any(|x| cur.iter().all(|&(r, q)| x.rem_euclid(q) != r.rem_euclid(q)));
    (ok, ps.len(), space)
}
fn rand_sys(rng: &mut Rng, ps: &[i128], kmax: usize, rmax: usize, sqfree: bool) -> Vec<Cls> {
    let rr = 1 + rng.below(rmax as u64) as usize; let mut v: Vec<Cls> = Vec::new();
    for _ in 0..rr {
        let mut q = 1; let k = 1 + rng.below(kmax as u64) as usize;
        for _ in 0..k { let p = ps[rng.below(ps.len() as u64) as usize]; if sqfree { if q % p != 0 { q *= p; } } else { q *= p; } }
        if rng.below(3) == 0 { q = ps[rng.below(ps.len().min(2) as u64) as usize]; } // bias to small moduli
        let r = rng.below(q as u64) as i128; if !v.contains(&(r, q)) { v.push((r, q)); }
    }
    v
}
fn mode_incong(cnt: u64, seed: u64) {
    let mut rng = Rng(seed);
    let sets: Vec<(Vec<i128>, bool)> = vec![(vec![2, 3, 5, 7], true), (vec![3, 5, 7, 11], true), (vec![2, 3, 5, 7, 11, 13], true), (vec![2, 3, 5], false)];
    for (ps, sq) in &sets {
        let (mut n, mut unc, mut bad_ie, mut bad_el, mut bug_wrong, mut maxsp) = (0, 0, 0, 0, 0, 0i128);
        for _ in 0..cnt {
            let c = rand_sys(&mut rng, ps, 3, 14, *sq);
            if sys_lcm(&c) > 400_000 { continue; }
            n += 1; let b = cov_brute(&c); if b { unc += 1; }
            if cov_ie(&c) != b { bad_ie += 1; }
            if *sq { let (e, _, sp) = cov_elim(&c, false); if e != b { bad_el += 1; } maxsp = maxsp.max(sp);
                     let (eb, _, _) = cov_elim(&c, true); if eb != b { bug_wrong += 1; } }
        }
        println!("incong primes={:?} sqfree={} systems={} uncovered={} covered={} IE-mismatch={} ELIM-mismatch={} max-live-space={} | CONTROL buggy-elim wrong={}", ps, sq, n, unc, n - unc, bad_ie, bad_el, maxsp, bug_wrong);
    }
}
// ---- pinned instance from an incongruence system ----
struct Pin { vs: Vec<i128>, q: i128, l: i128, a: i128 }
fn build_pin(c: &[Cls], a_min: i128, ctrl: u32, pad: usize, lbase: i128) -> Pin {
    let l = lcm(lbase, sys_lcm(c));
    let mut a = a_min.max(4);
    loop { let q = 2 * a + 1; if is_prime(q) && l % q != 0 { break; } a += 1; }
    let q = 2 * a + 1; let inv2 = (q + 1) / 2;
    let mut vs: Vec<i128> = (1..a).map(|j| j * l).collect(); vs.push(2 * a * l);
    for &(rho, qq) in c {
        let rho = rho.rem_euclid(qq); let g = gcd(rho, qq); // gcd(0,Q)=Q
        let cq = if ctrl == 1 { ((g + 1) * inv2).rem_euclid(q) } else { (g * inv2).rem_euclid(q) };
        let mut cqq = -1; for u in 1..qq.max(2) { if gcd(u, qq) == 1 && (u * rho - g).rem_euclid(qq) == 0 { cqq = u; break; } }
        if qq == 1 { cqq = 0; }
        assert!(cqq >= 0, "no unit");
        let (cc, _) = crt(cq, q, cqq, qq).unwrap(); let cc = if cc == 0 { q * qq } else { cc };
        let w = cc * (l / qq); if !vs.contains(&w) { vs.push(w); }
    }
    let mut v = 2 * a + 1; let mut added = 0;
    while added < pad { if !matches!(v % q, 0) && v % q != a && v % q != a + 1 && !vs.contains(&(v * l)) { vs.push(v * l); added += 1; } v += 1; }
    Pin { vs, q, l, a }
}
fn mode_pin(cnt: u64, seed: u64, which: u32, ctrl: u32, pad: usize) {
    let mut rng = Rng(seed);
    let (ps, sq): (Vec<i128>, bool) = match which { 0 => (vec![3, 5, 7], true), 1 => (vec![2, 3, 5, 7], true), _ => (vec![2, 3, 5], false) };
    let (mut n, mut yes, mut mism, mut gapfail) = (0, 0, 0, 0);
    for _ in 0..cnt {
        let c = rand_sys(&mut rng, &ps, 3, 9, sq);
        if c.iter().any(|&(_, q)| q == 1) { continue; }
        let maxq = c.iter().map(|&(_, q)| q).max().unwrap();
        let amin = if ctrl == 2 { (maxq + 1) / 2 } else { (3 * maxq + 1) / 2 }; // good: q=2a+1 >= 3Q
        let p = build_pin(&c, amin, ctrl, pad, 1);
        let unc = cov_brute(&c);
        let fe = feasible_lift(&p.vs, p.l, 2, p.q);
        let ge = !fe.is_empty();
        let fg = feasible_lift(&p.vs, p.l, 8 * p.q - 1, 4 * p.q * p.q); // level 2/q - 1/(4q^2)
        n += 1; if unc { yes += 1; }
        if ge != unc { mism += 1; if mism <= 3 { println!("  mismatch sys={:?} a={} q={} L={} unc={} ge={}", c, p.a, p.q, p.l, unc, ge); } }
        if !unc && !fg.is_empty() { gapfail += 1; }
    }
    println!("pin which={} ctrl={} pad={} instances={} uncovered(sat)={} covered(unsat)={} decision-mismatch={} no-gap-violations={}", which, ctrl, pad, n, yes, n - yes, mism, gapfail);
}
// backward direction: anchor + arbitrary speeds -> kill classes on m (s = 2 + q m)
fn cres(x: i128, m: i128) -> i128 { let r = x.rem_euclid(m); if 2 * r > m { r - m } else { r } }
fn mode_back(cnt: u64, seed: u64, ctrl: u32) {
    let mut rng = Rng(seed);
    let (mut n, mut yes, mut mism, mut struct_bad, mut maxl) = (0, 0, 0, 0, 0usize);
    for it in 0..cnt {
        let l: i128 = if it % 2 == 0 { 105 } else { 60 };
        let ps = primes_of(l);
        // gadgets from a random system with moduli | l, plus random extra speeds
        let mut c = rand_sys(&mut rng, &ps, 3, 7, false); c.retain(|&(_, q)| l % q == 0 && q > 1);
        let a0 = 3 * l / 2 + 1 - (rng.below(l as u64) as i128); // sometimes below the 3Q<=q condition: kill sets of >1 class
        let p = build_pin(&c, a0, 0, 0, l); assert!(p.l == l);
        let mut vs = p.vs.clone(); let q = p.q;
        let extra = rng.below(4) as usize;
        for _ in 0..extra { let w = 1 + rng.below((3 * q * l) as u64) as i128; if w % l != 0 && !vs.contains(&w) { vs.push(w); } }
        let ws: Vec<i128> = vs.iter().cloned().filter(|w| w % l != 0).collect();
        // m-scan decision
        let s0 = if ctrl == 1 { 1 } else { 2 };
        let mut killed = vec![false; l as usize];
        for &w in &ws {
            let mut ks = Vec::new();
            for m in 0..l { let s = s0 + q * m; if cres(w * s, q * l).abs() < 2 * l { killed[m as usize] = true; ks.push(m); } }
            if w % q != 0 { // structure: union of classes mod L/d, count <= ceil((4L-1)/(qd))
                let d = gcd(w, l); let md = l / d;
                let mut cls: Vec<i128> = ks.iter().map(|&m| m % md).collect(); cls.sort(); cls.dedup();
                let union_ok = ks.len() as i128 == cls.len() as i128 * d;
                let bound = (4 * l - 1 + q * d - 1) / (q * d);
                if !union_ok || cls.len() as i128 > bound { struct_bad += 1; }
                maxl = maxl.max(cls.len());
            }
        }
        let scan = killed.iter().any(|&k| !k);
        let fe = feasible_lift(&vs, l, 2, q);
        n += 1; if scan { yes += 1; }
        if scan != !fe.is_empty() { mism += 1; if mism <= 3 { println!("  back mismatch L={} a={} q={} ws={:?} scan={} fe={:?}", l, p.a, q, ws, scan, fe.iter().take(4).map(|(x,y)| (x.n,x.d,y.n,y.d)).collect::<Vec<_>>()); } }
    }
    println!("back ctrl={} instances={} yes={} no={} scan-vs-interval-decider mismatch={} kill-set-structure violations={} max classes per speed={}", ctrl, n, yes, n - yes, mism, struct_bad, maxl);
}
// ML(V) > delta ?  (ML has denominator dividing some v+v' <= 2 maxV)
fn ml_gt(vs: &[i128], dn: i128, dd: i128) -> bool { let mx = *vs.iter().max().unwrap(); let b = 2 * mx; !feasible(vs, add(mul(mul(2, b), dn), 1), mul(mul(2, b), dd)).is_empty() } // level dn/dd + 1/(2b dd)
fn mode_gw(amax: i128, xscan: i128) {
    let mut tight = Vec::new();
    for a in 4..=amax { let mut v: Vec<i128> = (1..a).collect(); v.push(a + 1); v.push(2 * a); v.sort();
        let n = v.len() as i128; let gt = ml_gt(&v, 1, n + 1); if !gt { tight.push(a); } }
    let mut cbad = 0; for a in 4..=amax { let full: Vec<i128> = (1..=a + 1).collect(); let mut an: Vec<i128> = (1..a).collect(); an.push(2 * a);
        if ml_gt(&full, 1, a + 2) { cbad += 1; } if !ml_gt(&an, 1, a + 1) { cbad += 1; } if ml_gt(&an, 2, 2 * a + 1) { cbad += 1; } }
    println!("gw control: [a+1] tight, ML(A_a) > 1/(a+1), not > 2/(2a+1): violations={}", cbad);
    println!("gw: a in 4..{} with ML(A_a u {{a+1}}) = 1/(a+2) (tight): {:?}", amax, tight);
    // which single speeds x make A_a u {x} tight, x <= 4a
    for a in 4..=xscan { let mut hits = Vec::new();
        for x in 1..=4 * a { if x < a || x == 2 * a { continue; } let mut v: Vec<i128> = (1..a).collect(); v.push(2 * a); v.push(x); v.sort();
            if !ml_gt(&v, 1, a + 2) { hits.push(x); } }
        println!("  a={} killers x<=4a with A_a u {{x}} tight: {:?}", a, hits); }
}
fn mode_sanchor(smax: i128, amax: i128) {
    for s in 2..=smax { let mut fails = Vec::new(); let mut cnt = 0;
        for a in 4..=amax { let mut v: Vec<i128> = (1..a).collect(); v.push(s * a); let d = a * s + 1;
            let f0 = feasible(&v, s, d);
            let two = f0.len() == 2 && f0.iter().all(|(l, h)| l.cmp(h) == Ordering::Equal) && f0[0].0.cmp(&F::new(s, d)) == Ordering::Equal && f0[1].0.cmp(&F::new(d - s, d)) == Ordering::Equal;
            let above = ml_gt(&v, s, d);
            cnt += 1; if !two || above { fails.push(a); } }
        println!("sanchor s={} a=4..{}: ML = s/(as+1) with maximisers exactly +-s/(as+1): {} of {} (fail a: {:?})", s, amax, cnt - fails.len(), cnt, fails); }
}
fn main() {
    let a: Vec<String> = env::args().collect();
    let g = |i: usize| -> u64 { a[i].parse().unwrap() };
    match a[1].as_str() {
        "incong" => mode_incong(g(2), g(3)),
        "pin" => mode_pin(g(2), g(3), g(4) as u32, g(5) as u32, g(6) as usize),
        "back" => mode_back(g(2), g(3), g(4) as u32),
        "gw" => mode_gw(g(2) as i128, g(3) as i128),
        "sanchor" => mode_sanchor(g(2) as i128, g(3) as i128),
        _ => panic!("mode"),
    }
}
