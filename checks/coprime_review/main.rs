// Own code. Exact integer arithmetic (i128, every product checked), no floats in any decision.
// Modes: lift schain transfer toy bits shifts2 shifts3 shifts4 a3 geo
use std::env;

type I = i128;
fn mul(a: I, b: I) -> I { a.checked_mul(b).expect("OVERFLOW mul") }
fn add(a: I, b: I) -> I { a.checked_add(b).expect("OVERFLOW add") }
fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn pw(b: I, e: u32) -> I { let mut r: I = 1; for _ in 0..e { r = mul(r, b); } r }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x >> 12; x ^= x << 25; x ^= x >> 27; self.0 = x; x.wrapping_mul(0x2545F4914F6CDD1D) }
    fn range(&mut self, lo: i64, hi: i64) -> i64 { lo + (self.next() % ((hi - lo + 1) as u64)) as i64 } // inclusive
}

// ---------- exact fractions (n/d, d>0, normalised) ----------
#[derive(Clone, Copy, Debug)]
struct Fr { n: I, d: I }
impl Fr {
    fn new(n: I, d: I) -> Fr { assert!(d != 0); let (n, d) = if d < 0 { (-n, -d) } else { (n, d) }; let g = gcd(n, d).max(1); Fr { n: n / g, d: d / g } }
    fn int(n: I) -> Fr { Fr { n, d: 1 } }
    fn add(self, o: Fr) -> Fr { Fr::new(add(mul(self.n, o.d), mul(o.n, self.d)), mul(self.d, o.d)) }
    fn sub(self, o: Fr) -> Fr { Fr::new(add(mul(self.n, o.d), -mul(o.n, self.d)), mul(self.d, o.d)) }
    fn mulf(self, o: Fr) -> Fr { Fr::new(mul(self.n, o.n), mul(self.d, o.d)) }
    fn divi(self, k: I) -> Fr { Fr::new(self.n, mul(self.d, k)) }
    fn cmp(self, o: Fr) -> std::cmp::Ordering { mul(self.n, o.d).cmp(&mul(o.n, self.d)) }
    fn le(self, o: Fr) -> bool { self.cmp(o) != std::cmp::Ordering::Greater }
    fn lt(self, o: Fr) -> bool { self.cmp(o) == std::cmp::Ordering::Less }
    fn ge(self, o: Fr) -> bool { o.le(self) }
    fn dist(self) -> Fr { let r = self.n.rem_euclid(self.d); Fr::new(r.min(self.d - r), self.d) }
    fn dec(self, digits: u32) -> String { let s = if self.n < 0 { "-" } else { "" }; let n = self.n.abs(); let sc = pw(10, digits); let v = mul(n, sc) / self.d; format!("{}{}.{:0w$}", s, v / sc, v % sc, w = digits as usize) }
    fn show(self) -> String { if self.d == 1 { format!("{}", self.n) } else { format!("{}/{}", self.n, self.d) } }
}
fn half() -> Fr { Fr::new(1, 2) }

// ---------- primes / radical ----------
fn prime_factors(mut n: I, out: &mut Vec<I>) { let mut p: I = 2; n = n.abs(); while mul(p, p) <= n { if n % p == 0 { if !out.contains(&p) { out.push(p); } while n % p == 0 { n /= p; } } p += 1; } if n > 1 && !out.contains(&n) { out.push(n); } }

// ---------- exact decision of LONELY at threshold delta = (q-2p)/(2q) i.e. 1/2 - p/q ----------
// exists t with dist(t v) >= delta for all v in V ?  left endpoints of feasible components are t=(n+delta)/v.
fn lonely_exact(v: &[I], p: I, q: I) -> bool {
    let dn = q - 2 * p; // delta = dn/(2q)
    for &w in v {
        for n in 0..w {
            let num = add(mul(2 * q, n), dn); // t = num/(2 q w)
            let den = mul(2 * q, w);
            let mut ok = true;
            for &u in v {
                let x = mul(u, num).rem_euclid(den);
                let d = x.min(den - x);
                if mul(d, 2 * q) < mul(dn, den) { ok = false; break; }
            }
            if ok { return true; }
        }
    }
    false
}

fn cdiv(a: I, b: I) -> I { assert!(b > 0); -((-a).div_euclid(b)) }
// complete decision using the smallest speed as the arc generator: all feasible t lie in arcs of the smallest speed
fn lonely_fast(v: &[I], p: I, q: I) -> bool {
    let dn = q - 2 * p; let v0 = *v.iter().min().unwrap();
    let feas = |num: I, den: I| -> bool { for &u in v { let x = mul(u, num).rem_euclid(den); let d = x.min(den - x); if mul(d, 2 * q) < mul(dn, den) { return false; } } true };
    for n in 0..v0 {
        // left endpoint from v0 itself
        if feas(add(mul(2 * q, n), dn), mul(2 * q, v0)) { return true; }
        for &w in v {
            if w == v0 { continue; }
            let lo = cdiv(mul(w, add(mul(2 * q, n), dn)) - mul(dn, v0), mul(2 * q, v0));
            let hi = (mul(w, mul(2 * q, n + 1) - dn) - mul(dn, v0)).div_euclid(mul(2 * q, v0));
            let mut m = lo; while m <= hi { if feas(add(mul(2 * q, m), dn), mul(2 * q, w)) { return true; } m += 1; }
        }
    }
    false
}
// feasible t list (all left and right endpoints that are feasible) for pointwise tests; returns fractions in [0,1)
fn feasible_points(v: &[I], p: I, q: I) -> Vec<Fr> {
    let dn = q - 2 * p; let mut out = vec![];
    for &w in v { for n in 0..w { for sg in [1i128, -1] {
        let den = mul(2 * q, w); let num = add(mul(2 * q, n), sg * dn);
        let mut ok = true;
        for &u in v { let x = mul(u, num).rem_euclid(den); let d = x.min(den - x); if mul(d, 2 * q) < mul(dn, den) { ok = false; break; } }
        if ok { out.push(Fr::new(num.rem_euclid(den), den)); }
    } } }
    out.sort_by(|a, b| a.cmp(*b)); out.dedup_by(|a, b| a.cmp(*b) == std::cmp::Ordering::Equal); out
}

// ---------- chain conditions on y:  dist(c y - 1/2) <= coef * eps / 3^k ----------
#[derive(Clone, Copy)]
struct Ch { c: I, k: u32 }
fn tol(coef: Fr, eps: Fr, k: u32) -> Fr { coef.mulf(eps).divi(pw(3, k)) }
fn chains_ok(y: Fr, chs: &[Ch], coef: Fr, eps: Fr) -> bool {
    for ch in chs { let x = y.mulf(Fr::int(ch.c)); if !x.sub(half()).dist().le(tol(coef, eps, ch.k)) { return false; } }
    true
}
fn exists_y(chs: &[Ch], coef: Fr, eps: Fr) -> bool {
    for ch in chs { for n in 0..ch.c { for sg in [1i128, -1] {
        let y = Fr::int(n).add(half()).add(tol(coef, eps, ch.k).mulf(Fr::int(sg))).divi(ch.c);
        let y = Fr::new(y.n.rem_euclid(y.d), y.d);
        if chains_ok(y, chs, coef, eps) { return true; }
    } } }
    false
}

fn build_set(anchor_l: I, chains: &[Ch], q: I) -> (Vec<I>, Vec<I>) {
    let mut a: Vec<I> = vec![];
    for ch in chains { for j in 0..=ch.k { let x = mul(ch.c, pw(3, j)); if !a.contains(&x) { a.push(x); } } }
    a.sort();
    let mut v = vec![mul(q, anchor_l)];
    for &x in &a { v.push(add(mul(q, x), 1)); }
    (v, a)
}

// =============== mode lift ===============
fn mode_lift() {
    let mut r = Rng(0x1234567);
    let n = 20000; let mut pass_prod = 0; let mut pass_rad = 0; let mut one_even = 0; let mut ident = 0;
    let (mut ctrl_fail, mut missing_fail, mut missing_tot, mut skipped) = (0, 0, 0, 0);
    for _ in 0..n {
        let sz = r.range(1, 6) as usize; let mut a: Vec<I> = vec![];
        while a.len() < sz { let x = r.range(1, 60) as I; if !a.contains(&x) { a.push(x); } }
        let l = r.range(1, 12) as I;
        let mut prod: I = mul(2, l); let mut pf = vec![]; prime_factors(2 * l, &mut pf);
        let mut ok = true;
        for i in 0..a.len() { for j in i + 1..a.len() { let d = (a[i] - a[j]).abs(); prime_factors(d, &mut pf); match prod.checked_mul(d) { Some(x) => prod = x, None => ok = false } } }
        let radp: I = pf.iter().fold(1, |s, &p| mul(s, p));
        let kk = r.range(1, 3) as I;
        let check = |q: I| -> (bool, bool) {
            let mut v = vec![mul(q, l)]; for &x in &a { v.push(add(mul(q, x), 1)); }
            let mut co = true; for i in 0..v.len() { for j in i + 1..v.len() { if gcd(v[i], v[j]) != 1 { co = false; } } }
            let ev = v.iter().filter(|&&x| x % 2 == 0).count() == 1; (co, ev)
        };
        // identity t(Qa+1) = a (Qt) + t on a random rational t, as exact fractions
        let qr = mul(radp, kk);
        let t = Fr::new(r.range(0, 1000) as I, r.range(1, 1000) as I);
        let mut idok = true; for &x in &a { let lhs = t.mulf(Fr::int(add(mul(qr, x), 1))); let y = t.mulf(Fr::int(qr)); let rhs = y.mulf(Fr::int(x)).add(t); if lhs.cmp(rhs) != std::cmp::Ordering::Equal { idok = false; } }
        if idok { ident += 1; }
        let (co2, ev2) = check(qr); if co2 { pass_rad += 1; } if ev2 { one_even += 1; }
        if ok { let (co1, _) = check(mul(prod, kk)); if co1 { pass_prod += 1; } } else { skipped += 1; }
        // control: Q an unrelated even multiple of l (no difference factors)
        let qc = mul(2 * l, r.range(1, 5) as I); let (coc, _) = check(qc); if !coc { ctrl_fail += 1; }
        // control: radical missing one prime p of a difference (p odd, not dividing l*2): fail frequency
        for &p in &pf { if p > 2 && (2 * l) % p != 0 { let q2 = mul(qr / p, kk); if q2 > 0 { missing_tot += 1; let (c3, _) = check(q2); if !c3 { missing_fail += 1; } } } }
    }
    println!("lift: {} random (A,l); Q=full product: pairwise coprime {} (skipped overflow {}); Q=2*rad(l*prod diffs)*k: pairwise coprime {} of {}; exactly one even {} of {}; identity {} of {}", n, pass_prod, skipped, pass_rad, n, one_even, n, ident, n);
    println!("control Q=unrelated even multiple of l: NOT coprime in {} of {}; control radical missing one odd prime of a difference: not coprime in {} of {} ", ctrl_fail, n, missing_fail, missing_tot);
}

// =============== mode schain (grid test of Lemma schain on integer grid) ===============
fn dd(x: I, d: I) -> I { let r = x.rem_euclid(d); r.min(d - r) }
fn mode_schain() {
    let mut r = Rng(0xABCDEF);
    let qs: [I; 12] = [9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48];
    let (mut tot_pts, mut viol, mut inst_with_pts) = (0u64, 0u64, 0);
    let mut worst = [Fr::int(0); 3]; // max observed ratios of the three conclusions to their bounds
    let n_inst = 160;
    for _ in 0..n_inst {
        let q = qs[r.range(0, 11) as usize]; let pmax = (q - 1) / 8; if pmax < 1 { continue; } // p/q < 1/8
        let p = r.range(1, pmax as i64) as I;
        if 8 * p >= q { continue; }
        let l = r.range(1, 6) as I; let c = r.range(1, 9) as I; let k0 = r.range(2, 3) as u32; let k = r.range(1, 3) as u32;
        let mut d = 2 * q; while d < 900 { d += 2 * q; }
        let ed = mul(p, d) / q; let half_d = d / 2; let dl = half_d - ed; // delta' in units 1/d
        let three = |e: u32| pw(3, e);
        let mut pts = 0u64; let mut v = 0u64;
        for iy in 0..d {
            if dd(mul(l, iy), d) < dl { continue; }
            for is in 0..d {
                let mut ok = true;
                for j in 0..=k0 { if dd(add(mul(mul(three(j), l), iy), is), d) < dl { ok = false; break; } }
                if !ok { continue; }
                for j in 0..=k { if dd(add(mul(mul(three(j), c), iy), is), d) < dl { ok = false; break; } }
                if !ok { continue; }
                pts += 1;
                // conclusions (units 1/d): a1 = dist(Ly-1/2); (i) a1*3^(k0-1) <= ed ; s: dist(s)*3^(k0-1) <= ed*(3^(k0-1)+1); (ii) dist(cy-1/2)*3^k*3^(k0-1) <= ed*(2*3^(k0-1)+1)
                let a1 = dd(mul(l, iy) - half_d, d); let s1 = dd(is, d); let a2 = dd(mul(c, iy) - half_d, d);
                let t0 = three(k0 - 1);
                let b1 = mul(a1, t0) <= ed; let b2 = mul(s1, t0) <= mul(ed, t0 + 1); let b3 = mul(mul(a2, three(k)), t0) <= mul(ed, 2 * t0 + 1);
                if !(b1 && b2 && b3) { v += 1; }
                let rt = [Fr::new(mul(a1, t0), ed), Fr::new(mul(s1, t0), mul(ed, t0 + 1)), Fr::new(mul(mul(a2, three(k)), t0), mul(ed, 2 * t0 + 1))];
                for i in 0..3 { if rt[i].cmp(worst[i]) == std::cmp::Ordering::Greater { worst[i] = rt[i]; } }
            }
        }
        tot_pts += pts; viol += v; if pts > 0 { inst_with_pts += 1; }
    }
    println!("schain grid (eps'<1/8): instances {} with hypothesis points {}, total hypothesis grid points {}, VIOLATIONS {}", n_inst, inst_with_pts, tot_pts, viol);
    println!("max observed ratio to the lemma bound (1 = tight): (i) theta_L {}  s~ {}  (ii) theta_c {}", worst[0].dec(4), worst[1].dec(4), worst[2].dec(4));
    // controls
    // (a) no anchor: y=0,s=1/2 satisfies chain conditions for every odd multiplier chain
    let mut ctrl_noanchor = 0; let mut ctrl_total = 0;
    for _ in 0..60 {
        let q = qs[r.range(0, 11) as usize]; let p = r.range(1, ((q - 1) / 8).max(1) as i64) as I; if 8 * p >= q { continue; }
        let l = r.range(1, 6) as I; let c = r.range(1, 9) as I; let k0 = 2u32; let k = 2u32;
        let mut d = 2 * q; while d < 400 { d += 2 * q; }
        let ed = mul(p, d) / q; let dl = d / 2 - ed; ctrl_total += 1;
        let mut found = false;
        'o: for iy in 0..d { for is in 0..d {
            let mut ok = true;
            for j in 0..=k0 { if dd(add(mul(mul(pw(3, j), l), iy), is), d) < dl { ok = false; break; } }
            if ok { for j in 0..=k { if dd(add(mul(mul(pw(3, j), c), iy), is), d) < dl { ok = false; break; } } }
            if !ok { continue; }
            let t0 = pw(3, k0 - 1);
            // anchor dropped: conclusion (ii) check
            let a2 = dd(mul(c, iy) - d / 2, d);
            if mul(mul(a2, pw(3, k)), t0) > mul(ed, 2 * t0 + 1) { found = true; break 'o; }
        } }
        if found { ctrl_noanchor += 1; }
    }
    println!("control (anchor dropped): conclusion (ii) fails for some (y,s) in {} of {} instances (must be > 0 for the anchor to be needed)", ctrl_noanchor, ctrl_total);
    // (b) hypothesis eps'<1/8 violated: eps' in [1/8, 3/20) and larger
    for (p, q) in [(1i128, 7i128), (1, 6), (3, 20), (1, 5), (2, 9)] {
        let mut viol_b = 0u64; let mut pts_b = 0u64;
        for l in 1..=4 { for c in 1..=7 { for &(k0, k) in &[(2u32, 1u32), (2, 2), (3, 2)] {
            let mut d = 2 * q; while d < 600 { d += 2 * q; }
            let ed = mul(p, d) / q; let dl = d / 2 - ed;
            for iy in 0..d { if dd(mul(l, iy), d) < dl { continue; } for is in 0..d {
                let mut ok = true;
                for j in 0..=k0 { if dd(add(mul(mul(pw(3, j), l), iy), is), d) < dl { ok = false; break; } }
                if ok { for j in 0..=k { if dd(add(mul(mul(pw(3, j), c), iy), is), d) < dl { ok = false; break; } } }
                if !ok { continue; } pts_b += 1;
                let t0 = pw(3, k0 - 1);
                let a1 = dd(mul(l, iy) - d / 2, d); let s1 = dd(is, d); let a2 = dd(mul(c, iy) - d / 2, d);
                if !(mul(a1, t0) <= ed && mul(s1, t0) <= mul(ed, t0 + 1) && mul(mul(a2, pw(3, k)), t0) <= mul(ed, 2 * t0 + 1)) { viol_b += 1; }
            } }
        } } }
        println!("control eps'={}/{}: hypothesis points {}, violations of the conclusions {}", p, q, pts_b, viol_b);
    }
}

// =============== mode transfer ===============
fn mode_transfer() {
    let mut r = Rng(0x777);
    let n_inst = 1500; let mut pat = [0u32; 8]; let (mut viol_pat, mut viol_pt, mut pts_checked) = (0, 0, 0u64);
    let (mut noanchor_bad, mut w1_bad, mut lift_noop) = (0, 0, 0);
    let mut done = 0;
    for _ in 0..n_inst {
        let q = r.range(9, 40) as I; let pmax = (q - 1) / 8; if pmax < 1 { continue; } let p = r.range(1, pmax as i64) as I; if 8 * p >= q { continue; }
        let eps = Fr::new(p, q);
        let l = r.range(1, 6) as I; let k0 = r.range(2, 3) as u32; let nex = r.range(1, 2);
        let mut chs = vec![Ch { c: l, k: k0 }];
        for _ in 0..nex { chs.push(Ch { c: r.range(1, 8) as I, k: r.range(1, 3) as u32 }); }
        let qq = mul(2 * l, r.range(1, 4) as I);
        let (v, _a) = build_set(l, &chs, qq);
        let sum: I = v.iter().sum(); if sum > 400000 { continue; }
        done += 1;
        let g = lonely_exact(&v, p, q);
        if lonely_fast(&v, p, q) != g { println!("FAST/SLOW MISMATCH"); }
        let w2 = Fr::int(2).add(Fr::new(1, pw(3, k0 - 1)));
        let e2 = exists_y(&chs, w2, eps);
        // E1 : tolerance (eps - 1/Q)/3^k  -> coef = 1 - 1/(Q eps)
        let e1 = if Fr::new(1, qq).lt(eps) { exists_y(&chs, Fr::int(1).sub(Fr::new(1, qq).mulf(Fr::new(q, p))), eps) } else { false };
        let idx = (e1 as usize) * 4 + (g as usize) * 2 + (e2 as usize); pat[idx] += 1;
        if (e1 && !g) || (g && !e2) { viol_pat += 1; }
        // pointwise: every feasible t gives y=Q t satisfying the three conclusions (i)(ii) incl. s = t
        if g {
            let pts = feasible_points(&v, p, q);
            // also midpoints of adjacent feasible points when feasible
            let mut test_pts = pts.clone();
            for w in pts.windows(2) { let m = w[0].add(w[1]).divi(2); test_pts.push(m); }
            let dl = half().sub(eps);
            for t in test_pts {
                // feasibility of t
                let mut feas = true; for &u in &v { if t.mulf(Fr::int(u)).dist().lt(dl) { feas = false; break; } }
                if !feas { continue; }
                pts_checked += 1;
                let y = t.mulf(Fr::int(qq)); let s = t;
                let t0 = pw(3, k0 - 1);
                let a1 = y.mulf(Fr::int(l)).sub(half()).dist();
                let ok1 = a1.mulf(Fr::int(t0)).le(eps);
                let ok2 = s.dist().mulf(Fr::int(t0)).le(eps.mulf(Fr::int(t0 + 1)));
                let mut ok3 = true; for ch in &chs { let x = y.mulf(Fr::int(ch.c)).sub(half()).dist(); if !x.le(tol(w2, eps, ch.k)) { ok3 = false; } }
                if !(ok1 && ok2 && ok3) { viol_pt += 1; }
            }
        }
        // control 1: drop the anchor: G' = ML(V minus anchor) >= delta'; the conclusion may fail
        { let vn: Vec<I> = v[1..].to_vec(); if lonely_exact(&vn, p, q) && !e2 { noanchor_bad += 1; } }
        // control 2: factor 2 replaced by 1
        { let e2w1 = exists_y(&chs, Fr::int(1), eps); if g && !e2w1 { w1_bad += 1; } }
        // control 3: the +1 dropped (speeds Q a): changes the answer?
        { let mut v0 = vec![mul(qq, l)]; for &a in &_a { v0.push(mul(qq, a)); } if lonely_exact(&v0, p, q) != g { lift_noop += 1; } }
    }
    println!("transfer: {} instances run. patterns (E1,G,E2) 000:{} 001:{} 010:{} 011:{} 100:{} 101:{} 110:{} 111:{}", done, pat[0], pat[1], pat[2], pat[3], pat[4], pat[5], pat[6], pat[7]);
    println!("pattern violations (E1 and not G, or G and not E2): {}; pointwise conclusion violations at {} feasible t: {}", viol_pat, pts_checked, viol_pt);
    println!("controls: anchor dropped -> G true but E2 false in {} instances; factor 2 replaced by 1 -> G true but E false in {}; +1 dropped changes G in {}", noanchor_bad, w1_bad, lift_noop);
}

// =============== mode toy: genuine pairwise coprime lifted sets, exact ML ===============
fn mode_toy() {
    let mut r = Rng(0x99);
    // parameter sets (eps = eps', delta=delta'), eps0', eps0, r chosen as in the proof
    let params: [(I, I, I, I, I, I, u32); 4] = [
        // (p,q)=eps ; (p0p,q0p)=eps0' ; (p0,q0)=eps0 ; rr
        (1, 20, 14, 100, 48, 1000, 0), // eps'=1/20, eps0'=0.14, eps0=0.048 ; r=0 (2+1)/20=0.15>0.14? checked below
        (1, 16, 3, 20, 3, 50, 1),
        (1, 12, 1, 5, 7, 100, 1),
        (1, 10, 9, 40, 2, 25, 2),
    ];
    let mut ctrl_q1 = 0; let mut ctrl_q1_tot = 0; let mut tot = 0; let mut y_true = 0; let mut n_true = 0; let mut viol = 0; let mut nonco = 0; let mut maxsum: I = 0; let mut skipped = 0;
    for &(p, q, p0p, q0p, p0, q0, _rr0) in params.iter() {
        let eps = Fr::new(p, q); let e0p = Fr::new(p0p, q0p); let e0 = Fr::new(p0, q0);
        // checks of the proof's parameter conditions
        let c1 = Fr::int(2).mulf(eps).lt(e0p); let c2 = e0p.lt(Fr::new(1, 4)) && e0p.lt(Fr::int(3).mulf(eps));
        let c3 = e0p.divi(3).lt(e0) && e0.lt(eps);
        if !(c1 && c2 && c3) { println!("param set eps'={} eps0'={} eps0={}: proof conditions violated, skipped", eps.show(), e0p.show(), e0.show()); continue; }
        let mut rr = 0u32; loop { if Fr::int(2).add(Fr::new(1, pw(3, rr))).mulf(eps).le(e0p) { break; } rr += 1; }
        let gapinv = { let x = eps.sub(e0); let c = Fr::new(x.d, x.n); (c.n + c.d - 1) / c.d }; // ceil(1/(eps-eps0))
        let mut cnt = 0; let mut loc_y = 0; let mut loc_n = 0;
        for _ in 0..400 {
            let l = [1i128, 3, 5][r.range(0, 2) as usize]; let k0 = r.range(1, 2) as u32; let k0p = k0 + rr + 1;
            let nex = r.range(1, 2); let mut chs = vec![Ch { c: l, k: k0p }]; let mut base = vec![Ch { c: l, k: k0 }];
            for _ in 0..nex { let c = r.range(1, 9) as I; let k = r.range(1, 2) as u32; chs.push(Ch { c, k }); base.push(Ch { c, k }); }
            // A and Q = 2 * rad(L * prod diffs) * ceil(1/(eps-eps0)) (radical version of the lifting lemma)
            let mut a: Vec<I> = vec![]; for ch in &chs { for j in 0..=ch.k { let x = mul(ch.c, pw(3, j)); if !a.contains(&x) { a.push(x); } } }
            let mut pf = vec![]; prime_factors(2 * l, &mut pf); for i in 0..a.len() { for j in i + 1..a.len() { prime_factors(a[i] - a[j], &mut pf); } }
            let radp: I = pf.iter().fold(1, |s, &x| mul(s, x));
            let qq = mul(radp, gapinv);
            let (v, _) = build_set(l, &chs, qq);
            let sum: I = v.iter().sum(); let _ = sum; if *v.iter().min().unwrap() > 3_000_000 { skipped += 1; continue; }
            if sum > maxsum { maxsum = sum; }
            // pairwise coprime and one even
            let mut co = true; for i in 0..v.len() { for j in i + 1..v.len() { if gcd(v[i], v[j]) != 1 { co = false; } } }
            if !co || v.iter().filter(|&&x| x % 2 == 0).count() != 1 { nonco += 1; }
            // base yes (completeness form): exists y with L y = 1/2 mod 1 exactly and |theta_c| <= eps0/3^k for all chains
            let mut yes = false; for n in 0..l { let y = Fr::new(2 * n + 1, 2 * l); if chains_ok(y, &base[1..], Fr::int(1), e0) { yes = true; } }
            // base no (soundness form): no y with all |theta_c| <= eps0'/3^k incl. clock (L,k0)
            let no = !exists_y(&base, Fr::int(1), e0p);
            let g_hi = lonely_fast(&v, eps.n, eps.d); // ML >= delta = 1/2 - eps
            // delta' = delta : the theorem (a) with eps'=eps
            if yes { // control: Q without the factor ceil(1/(eps-eps0))
                let (v1, _) = build_set(l, &chs, radp); ctrl_q1_tot += 1; if !lonely_fast(&v1, eps.n, eps.d) { ctrl_q1 += 1; } }
            tot += 1; cnt += 1;
            if yes { y_true += 1; loc_y += 1; if !g_hi { viol += 1; } }
            if no { n_true += 1; loc_n += 1; if g_hi { viol += 1; } }
        }
        println!("  param eps'=eps={} eps0'={} eps0={} r={} Q-factor ceil(1/(eps-eps0))={}: instances {} (base-yes {}, base-no {})", eps.show(), e0p.show(), e0.show(), rr, gapinv, cnt, loc_y, loc_n);
    }
    println!("control Q = rad only (no 1/(eps-eps0) factor): base-yes but ML<delta in {} of {}", ctrl_q1, ctrl_q1_tot);
    println!("toy end-to-end on genuinely pairwise coprime lifted sets: {} instances, base-yes {}, base-no {}, VIOLATIONS (yes but ML<delta, or no but ML>=delta) {}; not coprime / not exactly one even {}; skipped (too large for exact sweep) {}; max sum of speeds {}", tot, y_true, n_true, viol, nonco, skipped, maxsum);
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let m = a.get(1).map(|s| s.as_str()).unwrap_or("");
    match m {
        "lift" => mode_lift(), "schain" => mode_schain(), "transfer" => mode_transfer(), "toy" => mode_toy(),
        "bits" => bits::run(&a[2..]),
        "shifts" => shifts::run(&a[2..]),
        _ => println!("modes: lift schain transfer toy bits shifts"),
    }
}

mod bits;
mod shifts;
