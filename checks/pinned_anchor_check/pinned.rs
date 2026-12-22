// exact tests for the pinned-anchor reduction and the refined clock barrier.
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

// ---------- anchor lemma ----------
fn anchor(a: i128) -> Vec<i128> { let mut v: Vec<i128> = (1..a).collect(); v.push(2 * a); v }

fn mode_anchor(amax: i128, brute_max: i128) {
    let mut fails = 0; let mut ctrl_hits = 0; let mut tested = 0;
    for a in 4..=amax {
        let q = 2 * a + 1; let lam = F::new(2, q);
        let av = anchor(a);
        // (i) F(lambda) is exactly {2/q, 1-2/q}
        let f0 = feasible(&av, 2, q);
        let pts: Vec<F> = f0.iter().map(|x| x.0).collect();
        let ok0 = f0.len() == 2 && f0.iter().all(|(l, h)| l.cmp(h) == Ordering::Equal)
            && pts[0].cmp(&F::new(2, q)) == Ordering::Equal && pts[1].cmp(&F::new(q - 2, q)) == Ordering::Equal;
        // ML <= lambda: nothing above lambda + 1/(2*maxV*q)
        let up = feasible(&av, add(mul(2, mul(2 * (2 * a), 1)), 1), mul(q, 2 * (2 * a)));
        let ok_up = up.is_empty();
        // (ii) eps = 1/((a+1)q+1): F(lambda-eps) inside +-2/q +- eps
        let e = F::new(1, (a + 1) * q + 1); let d = lam.sub(&e);
        let fe = feasible(&av, d.n, d.d);
        let c1 = F::new(2, q); let c2 = F::new(q - 2, q);
        let inside = |x: &F| -> bool { (c1.sub(&e).le(x) && x.le(&c1.add(&e))) || (c2.sub(&e).le(x) && x.le(&c2.add(&e))) };
        let ok1 = fe.iter().all(|(l, h)| inside(l) && inside(h));
        // control: eps = 1/((a+1)q) (delta = 1/(a+1)) must produce a point outside
        let ec = F::new(1, (a + 1) * q); let dc = lam.sub(&ec);
        let fc = feasible(&av, dc.n, dc.d);
        let insc = |x: &F| -> bool { (c1.sub(&ec).le(x) && x.le(&c1.add(&ec))) || (c2.sub(&ec).le(x) && x.le(&c2.add(&ec))) };
        let ctrl = fc.iter().any(|(l, h)| !insc(l) || !insc(h));
        if ctrl { ctrl_hits += 1; }
        let mut okb = true;
        if a <= brute_max {
            let (ml, arg) = ml_brute(&av);
            okb = ml.cmp(&lam) == Ordering::Equal && arg.len() == 2;
        }
        tested += 1;
        if !(ok0 && ok_up && ok1 && okb) { fails += 1; println!("ANCHOR FAIL a={} ok0={} up={} ok1={} brute={}", a, ok0, ok_up, ok1, okb); }
    }
    println!("anchor: a=4..{} tested={} failures={} control(eps=1/((a+1)q)) produced outside points in {} of {}", amax, tested, fails, ctrl_hits, tested);
}

// ---------- reduction ----------
#[derive(Clone)]
struct Inst { vs: Vec<i128>, q: i128, l: i128, a: i128 }

// clauses: Vec of [(var, positive)] with 3 distinct vars; primes per var
fn build(nv: usize, clauses: &[[(usize, bool); 3]], ctrl: u32, a_override: i128) -> Inst { build_p(nv, clauses, ctrl, a_override, 0) }
fn build_p(nv: usize, clauses: &[[(usize, bool); 3]], ctrl: u32, a_override: i128, pad: usize) -> Inst {
    let primes_all = [3i128, 5, 7, 11, 13];
    let ps: Vec<i128> = primes_all[..nv].to_vec();
    let pmax = *ps.last().unwrap();
    let mut q = 2 * (pmax * pmax * pmax).max(4) + 1; while !is_prime(q) { q += 2; }
    let mut a = (q - 1) / 2;
    if a_override > 0 { a = a_override; q = 2 * a + 1; }
    let l: i128 = ps.iter().product();
    let half = if ctrl == 2 { 1 } else if ctrl == 3 { let t = (q - 1) / 2; (t * ((q + 1) / 2)) % q } else { (q + 1) / 2 }; // variant 2: c = 1 mod q (also valid); control 3: 2c = (q-1)/2 mod q (must fail)
    let mut vs: Vec<i128> = Vec::new();
    if ctrl != 1 { vs.push(2 * a * l); } // control 1: drop the pinning speed
    for v in (1..a).rev() { vs.push(v * l); }
    let gadget = |res: &[(i128, i128)]| -> i128 { // res: (prime, forbidden residue) ; returns speed c*L/Q
        let qq: i128 = res.iter().map(|x| x.0).product();
        let mut u = 0; loop {
            let c = half + q * u; assert!(u < qq);
            if res.iter().all(|&(p, r)| (c * r).rem_euclid(p) == 1) { return c * (l / qq); }
            u += 1; }
    };
    for &p in &ps { vs.push(q * l / p); } // Z: forbid x = 0 mod p
    for &p in &ps { for r in 3..p { vs.push(gadget(&[(p, r)])); } }
    for cl in clauses { let res: Vec<(i128, i128)> = cl.iter().map(|&(i, pos)| (ps[i], if pos { 1 } else { 2 })).collect(); vs.push(gadget(&res)); }
    let mut v2: Vec<i128> = Vec::new(); for &v in &vs { if !v2.contains(&v) { v2.push(v); } }
    let mut v = 2 * a + 1; let mut added = 0; while added < pad { v += 1; let r = v % q; if r != 0 && r != a && r != a + 1 { v2.push(v * l); added += 1; } }
    let vs = v2;
    Inst { vs, q, l, a }
}

fn sat(nv: usize, clauses: &[[(usize, bool); 3]]) -> bool {
    for m in 0..(1u32 << nv) { if clauses.iter().all(|cl| cl.iter().any(|&(i, pos)| (((m >> i) & 1) == 1) == pos)) { return true; } } false
}

// returns (ge_lambda, gt_lambda, ge_lambda_minus_gap)
fn decide(inst: &Inst) -> (bool, bool, bool) {
    let q = inst.q; let maxv = (*inst.vs.iter().max().unwrap()).max(10 * inst.q * inst.l); // any bound >= max V is valid
    let l = inst.l;
    let ge = !feasible_lift(&inst.vs, l, 2, q).is_empty();
    let den = mul(mul(2, maxv), q); // lambda + 1/(2 maxV q) = (4 maxV + 1)/(2 maxV q)
    let gt = !feasible_lift(&inst.vs, l, add(mul(4, maxv), 1), den).is_empty();
    let g = F::new(2, q).sub(&F::new(1, q * q));
    let gm = !feasible_lift(&inst.vs, l, g.n, g.d).is_empty();
    (ge, gt, gm)
}

fn all_clauses3() -> Vec<[(usize, bool); 3]> {
    let mut v = Vec::new();
    for m in 0..8u32 { v.push([(0, m & 1 == 1), (1, m & 2 == 2), (2, m & 4 == 4)]); }
    v
}

fn mode_red(ctrl: u32, a_override: i128) {
    let base = all_clauses3();
    let (mut ny, mut nn, mut bad) = (0, 0, 0);
    let mut nmax = 0; let mut vmax = 0;
    for mask in 0..256u32 {
        let cls: Vec<[(usize, bool); 3]> = (0..8).filter(|i| (mask >> i) & 1 == 1).map(|i| base[i]).collect();
        let s = sat(3, &cls);
        let inst = build(3, &cls, ctrl, a_override);
        nmax = nmax.max(inst.vs.len()); vmax = vmax.max(*inst.vs.iter().max().unwrap());
        let (ge, gt, gm) = decide(&inst);
        let ok = if s { ge && !gt } else { !gm };
        if s { ny += 1 } else { nn += 1 }
        if !ok { bad += 1; if bad <= 3 { println!("  mismatch mask={} sat={} ge={} gt={} ge_gap={}", mask, s, ge, gt, gm); } }
    }
    println!("red ctrl={} a_override={}: 256 formulas on 3 vars (sat {}, unsat {}), mismatches {}, max n {}, max speed {}", ctrl, a_override, ny, nn, bad, nmax, vmax);
}

// 4 variables, random 3-CNF, primes 3,5,7,11
fn mode_red4(count: u64, seed: u64, mlo: usize, mhi: usize, pad: usize, ctrl: u32) {
    let mut st = seed; let mut rnd = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
    let (mut ny, mut nn, mut bad) = (0, 0, 0); let mut nmax = 0; let mut vmax = 0;
    for _ in 0..count {
        let m = mlo + (rnd() as usize) % (mhi - mlo + 1);
        let mut cls = Vec::new();
        for _ in 0..m { let mut vars = vec![0usize, 1, 2, 3]; let drop = (rnd() % 4) as usize; vars.remove(drop);
            cls.push([(vars[0], rnd() & 1 == 1), (vars[1], rnd() & 1 == 1), (vars[2], rnd() & 1 == 1)]); }
        let s = sat(4, &cls);
        let inst = build_p(4, &cls, ctrl, 386, pad); // a=386 >= max clause modulus 5*7*11=385; q=773 prime
        nmax = nmax.max(inst.vs.len()); vmax = vmax.max(*inst.vs.iter().max().unwrap());
        let (ge, gt, gm) = decide(&inst);
        let ok = if s { ge && !gt } else { !gm };
        if s { ny += 1 } else { nn += 1 }
        if !ok { bad += 1; if bad <= 3 { println!("  mismatch sat={} {:?}", s, (ge, gt, gm)); } }
    }
    println!("red4 ctrl={} pad={}: {} random 3-CNF on 4 vars (sat {}, unsat {}), mismatches {}, max n {}, max speed {}", ctrl, pad, count, ny, nn, bad, nmax, vmax);
}

// independent brute-force check on tiny instances: one variable (prime 3), clauses impossible; use unit gadgets
fn mode_tiny() {
    // variable prime 3, a = 27 -> q = 55 (not prime, allowed: only coprimality to 3 is needed); forbid residues sets
    let mut bad = 0; let mut tot = 0;
    for a in [29i128, 35, 38] { // q = 57? 57 = 3*19 divisible by 3 -> skip such a
        let q = 2 * a + 1; if q % 3 == 0 || q % 5 == 0 { continue; }
        for mask in 0..256u32 { if mask.count_ones() < 6 { continue; } // forbid subset of residues mod 15 among {1,2,4,7,8,11,13,14} via gadgets on Q=15 (15 <= a)
            let l = 15i128; let half = (q + 1) / 2;
            let mut vs: Vec<i128> = vec![2 * a * l]; for v in (1..a).rev() { vs.push(v * l); }
            vs.push(q * l / 3); vs.push(q * l / 5);
            let units = [1i128, 2, 4, 7, 8, 11, 13, 14];
            let mut forb = Vec::new();
            for (i, &r) in units.iter().enumerate() { if (mask >> i) & 1 == 1 { forb.push(r); } }
            for &r in &forb { let mut u = 0; loop { let c = half + q * u; if (c * r).rem_euclid(15) == 1 { vs.push(c); break; } u += 1; } }
            // solutions: x mod 15 unit (not 0 mod 3, not 0 mod 5) and not in forb
            let solvable = (0..15).any(|x: i128| x % 3 != 0 && x % 5 != 0 && !forb.contains(&x));
            let (ml, _) = ml_brute(&vs);
            let lam = F::new(2, q); let gap = lam.sub(&F::new(1, q * q));
            let ok = if solvable { ml.cmp(&lam) == Ordering::Equal } else { ml.lt(&gap) };
            tot += 1; if !ok { bad += 1; println!("  tiny mismatch a={} mask={} ml={}/{}", a, mask, ml.n, ml.d); }
        }
    }
    println!("tiny (brute-force ML, independent of the decider): {} instances, mismatches {}", tot, bad);
}

// decider self-test against brute force
fn mode_self(cnt: u64, seed: u64) {
    let mut st = seed; let mut rnd = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
    let mut bad = 0;
    for _ in 0..cnt {
        let n = 1 + (rnd() % 5) as usize; let mut vs: Vec<i128> = (0..n).map(|_| 1 + (rnd() % 40) as i128).collect(); vs.sort(); vs.dedup();
        let (ml, _) = ml_brute(&vs);
        let dq = 2 + (rnd() % 40) as i128; let dp = 1 + (rnd() as i128 % (dq / 2));
        let d = F::new(dp, dq);
        let dec = !feasible(&vs, d.n, d.d).is_empty();
        if dec != d.le(&ml) { bad += 1; }
        let lsel = [1i128, 2, 3, 4, 6][(rnd() % 5) as usize];
        let dec2 = !feasible_lift(&vs, lsel, d.n, d.d).is_empty();
        if dec2 != d.le(&ml) { bad += 1; }
    }
    println!("self: {} random instances, deciders (plain and lifted) vs brute mismatches {}", cnt, bad);
}

// refined barrier: R(M) = max_{M<m<=mcap} M*U(m,M)/(2 phi(m)), compared with max m/phi(m)
fn mode_barrier(mmax: usize, cubic: bool) {
    let cap = if cubic { mmax * mmax * mmax } else { mmax * mmax * 4 };
    let mut spf = vec![0usize; cap + 1];
    for i in 2..=cap { if spf[i] == 0 { let mut j = i; while j <= cap { if spf[j] == 0 { spf[j] = i; } j += i; } } }
    let primes_of = |mut m: usize| -> Vec<usize> { let mut v = Vec::new(); while m > 1 { let p = spf[m]; v.push(p); while m % p == 0 { m /= p; } } v };
    println!("M | max over M<m<=M^2 of M U/(2phi) (num/den, at m) | max over M^2<m<=cap (num/den, at m) | cap");
    for big_m in 4..=mmax {
        let mut best1 = F::new(0, 1); let mut at1 = 0; let mut best2 = F::new(0, 1); let mut at2 = 0;
        let mcap = if cubic { big_m * big_m * big_m } else { cap };
        for m in (big_m + 1)..=mcap {
            let ps = primes_of(m);
            let phi: i128 = ps.iter().fold(m as i128, |acc, &p| acc / p as i128 * (p as i128 - 1));
            let nn = ((m - 1) / big_m) as i128; // a with 1 <= a < m/M  <=> a <= (m-1)/M
            let k = ps.len(); let mut cnt: i128 = 0;
            for s in 0..(1u32 << k) { let mut d: i128 = 1; let mut sg = 1; for i in 0..k { if (s >> i) & 1 == 1 { d *= ps[i] as i128; sg = -sg; } } cnt += sg * (nn / d); }
            let r = F::new(big_m as i128 * cnt, phi); // M * (2cnt) / (2 phi)
            if m <= big_m * big_m { if best1.lt(&r) { best1 = r; at1 = m; } } else if best2.lt(&r) { best2 = r; at2 = m; }
        }
        println!("{} | {}/{} at {} | {}/{} at {} | {}", big_m, best1.n, best1.d, at1, best2.n, best2.d, at2, mcap);
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    match a[1].as_str() {
        "anchor" => mode_anchor(a[2].parse().unwrap(), a[3].parse().unwrap()),
        "red" => mode_red(a[2].parse().unwrap(), a[3].parse().unwrap()),
        "red4" => mode_red4(a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap(), a.get(7).map(|x| x.parse().unwrap()).unwrap_or(0)),
        "tiny" => mode_tiny(),
        "self" => mode_self(a[2].parse().unwrap(), a[3].parse().unwrap()),
        "barrier" => mode_barrier(a[2].parse().unwrap(), a[3] == "cubic"),
        _ => panic!("mode"),
    }
}
