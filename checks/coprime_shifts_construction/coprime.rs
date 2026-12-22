// exact checks. i128 everywhere, overflow-checks on (rustc -O -C overflow-checks=on).
// Modes:
//   cert YN YD NN ND M R XMAX ETAN ETAD : pinning certificate search (pairwise coprime set P, allowed set (1/M)Z)
//   ttest YN YD M R XMAX COUNT SEED     : end-to-end test of the coprime transfer on random small bases (delta_Y=delta_N=Y)
//   allshift V1,V2,.. TOLDEN            : certified interval for ML_forall(V) (branch and bound, exact f at rational shifts)
//   anchors AMAX TOLDEN                 : ML_forall of pinned anchors A_a = {1..a-1, 2a}
use std::env;

fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
#[derive(Clone, Copy, Debug)]
struct Q { n: i128, d: i128 } // d > 0
fn q(n: i128, d: i128) -> Q { assert!(d != 0); let g = gcd(n, d).max(1); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
fn lt(a: Q, b: Q) -> bool { a.n.checked_mul(b.d).unwrap() < b.n.checked_mul(a.d).unwrap() }
fn le(a: Q, b: Q) -> bool { !lt(b, a) }
fn floor_div(a: i128, b: i128) -> i128 { let d = a / b; if (a % b != 0) && ((a < 0) != (b < 0)) { d - 1 } else { d } }
// ||x|| for x = n/d as rational
fn dist(n: i128, d: i128) -> Q { let r = n.rem_euclid(d); let m = r.min(d - r); q(m, d) }

// feasible set refinement: intervals [l,r] (closed), keep part where ||t v|| >= delta
fn refine(iv: &Vec<(Q, Q)>, v: i128, del: Q) -> Vec<(Q, Q)> {
    let mut out = Vec::new();
    for &(l, r) in iv {
        // s from floor(l*v - 1) to ceil(r*v)
        let s0 = floor_div(l.n.checked_mul(v).unwrap(), l.d) - 1;
        let s1 = floor_div(r.n.checked_mul(v).unwrap(), r.d) + 1;
        let mut s = s0;
        while s <= s1 {
            // [(s+del)/v, (s+1-del)/v]
            let a = q(s.checked_mul(del.d).unwrap() + del.n, v.checked_mul(del.d).unwrap());
            let b = q((s + 1).checked_mul(del.d).unwrap() - del.n, v.checked_mul(del.d).unwrap());
            let lo = if lt(l, a) { a } else { l };
            let hi = if lt(b, r) { b } else { r };
            if le(lo, hi) { out.push((lo, hi)); if out.len() > 300_000 { return vec![(q(-1,1), q(-1,1))]; } }
            s += 1;
        }
    }
    out
}
fn is_prime(n: i128) -> bool { if n < 2 { return false; } let mut i = 2; while i * i <= n { if n % i == 0 { return false; } i += 1; } true }
fn lcm(a: i128, b: i128) -> i128 { a / gcd(a, b) * b }

// Build pinning set: E (multiple of lcm(1..K0), ||E r/m|| > dY) then primes p > max(m,E), p<=xmax, ||p r/m|| > dY.
// Add primes in increasing order until good set at dN lies in (1/m)Z + [-eta, eta]. Returns (P, ok, worst distance).
fn build_cert(dy: Q, dn: Q, m: i128, r: i128, xmax: i128, eta: Q) -> (Vec<i128>, bool, Q) {
    let k0 = dn.d / dn.n; // floor(1/dN)
    let mut lam = 1i128; for j in 1..=k0 { lam = lcm(lam, j); }
    let good_at_star = |p: i128| -> bool { let dd = dist(p * r, m); lt(dy, dd) };
    let mut e = lam; let mut tries = 0;
    while !good_at_star(e) || e % m == 0 { e += lam; tries += 1; if tries > 10000 { break; } }
    let mut p_set = vec![e];
    let mut iv = vec![(q(0, 1), q(1, 1))];
    iv = refine(&iv, e, dn);
    let check = |iv: &Vec<(Q, Q)>| -> (bool, Q) {
        // every point of every interval within eta of (1/m)Z: interval [l,r] must satisfy: exists k with k/m - eta <= l and r <= k/m + eta
        let mut worst = q(0, 1); let mut ok = true;
        for &(l, rr) in iv {
            // nearest k for midpoint
            let mid = q(l.n * rr.d + rr.n * l.d, 2 * l.d * rr.d);
            let k = floor_div(2 * mid.n * m + mid.d, 2 * mid.d); // round(mid*m)
            let c = q(k, m);
            let dl = q((c.n * l.d - l.n * c.d).abs(), c.d * l.d);
            let dr = q((rr.n * c.d - c.n * rr.d).abs(), c.d * rr.d);
            let w = if lt(dl, dr) { dr } else { dl };
            if lt(worst, w) { worst = w; }
            if lt(eta, w) { ok = false; }
        }
        (ok, worst)
    };
    let mut p = (m.max(e)) + 1;
    loop {
        let (ok, worst) = check(&iv);
        if ok { return (p_set, true, worst); }
        if p > xmax { return (p_set, false, worst); }
        while p <= xmax && !(is_prime(p) && p != m && good_at_star(p)) { p += 1; }
        if p > xmax { let (ok, w) = check(&iv); return (p_set, ok, w); }
        p_set.push(p);
        iv = refine(&iv, p, dn);
        p += 1;
    }
}

fn ml_exact(a: &[i128]) -> Q { // max_t min ||t a_i||, candidates K/(a_i+a_j)
    let mut best = q(0, 1);
    for i in 0..a.len() { for j in i..a.len() {
        let s = a[i] + a[j];
        for kk in 1..s { let mut mn = q(1, 2);
            for &v in a { let dd = dist(kk * v, s); if lt(dd, mn) { mn = dd; } }
            if lt(best, mn) { best = mn; } }
    } }
    best
}
fn ml_ge(v: &[i128], del: Q) -> Option<bool> { // exact decision via refinement, small speeds first
    let mut vs = v.to_vec(); vs.sort();
    let mut iv = vec![(q(0, 1), q(1, 1))];
    for &x in &vs { iv = refine(&iv, x, del); if iv.is_empty() { return Some(false); } if iv[0].0.n == -1 { return None; } }
    Some(true)
}

struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn below(&mut self, n: u64) -> u64 { self.next() % n } }

fn primes_of(mut x: i128, out: &mut Vec<i128>) { x = x.abs(); let mut p = 2; while p * p <= x { if x % p == 0 { if !out.contains(&p) { out.push(p); } while x % p == 0 { x /= p; } } p += 1; } if x > 1 && !out.contains(&x) { out.push(x); } }

fn main() {
    let a: Vec<String> = env::args().collect();
    let pi = |i: usize| -> i128 { a[i].parse::<i128>().unwrap() };
    match a[1].as_str() {
        "cert" => {
            let dy = q(pi(2), pi(3)); let dn = q(pi(4), pi(5)); let m = pi(6); let r = pi(7); let xmax = pi(8); let eta = q(pi(9), pi(10));
            let (p, ok, worst) = build_cert(dy, dn, m, r, xmax, eta);
            // independent verification: pairwise coprime, coprime to m, all good at r/m strictly above dY
            let mut pc = true; for i in 0..p.len() { if gcd(p[i], m) != 1 { pc = false; } for j in i+1..p.len() { if gcd(p[i], p[j]) != 1 { pc = false; } } }
            let mut star = true; for &x in &p { if !lt(dy, dist(x * r, m)) { star = false; } }
            println!("P={:?}", p);
            println!("cert dY={}/{} dN={}/{} m={} r={} |P|={} maxP={} E={} pinned={} worst_eta={}/{} (~{:.6}) eta*m={:.6} pairwise_coprime={} good_at_star={}",
                dy.n, dy.d, dn.n, dn.d, m, r, p.len(), p.iter().max().unwrap(), p[0], ok, worst.n, worst.d, worst.n as f64 / worst.d as f64, (worst.n * m) as f64 / worst.d as f64, pc, star);
        }
        "ttest" => {
            // base A random small; delta = Y; pinning cert at (Y,Y) with allowed (1/m)Z.
            let del = q(pi(2), pi(3)); let m = pi(4); let r = pi(5); let xmax = pi(6); let count = pi(7) as usize; let mut rng = Rng(pi(8) as u64 | 1);
            let (p, ok, worst) = build_cert(del, del, m, r, xmax, q(pi(9), pi(10)));
            println!("P={:?} pinned={} eta={}/{}", p, ok, worst.n, worst.d);
            let eta = worst; let meta = q(eta.n * m, eta.d);
            let mut stats = [0usize; 12];
            for _ in 0..count {
                let n = 2 + rng.below(5) as usize; let mut av: Vec<i128> = Vec::new();
                while av.len() < n { let x = 1 + rng.below(14) as i128; if x % m != 0 && !av.contains(&x) { av.push(x); } }
                av.sort();
                let mla = ml_exact(&av);
                // Q: least even Q >= 30000 with m not dividing Q and P u {Qa+m} pairwise coprime (verified by gcd below);
                // the theorem's Q (product construction) is one such choice; the proof uses only coprimality and Q large.
                let mut qq: i128 = 30000; let mut found = false;
                while qq < 3_000_000 {
                    if qq % m != 0 {
                        let mut vv: Vec<i128> = p.clone(); for &x in &av { vv.push(qq * x + m); }
                        let mut okc = true; 'o: for i in 0..vv.len() { for j in i+1..vv.len() { if gcd(vv[i], vv[j]) != 1 { okc = false; break 'o; } } }
                        if okc { found = true; break; }
                    }
                    qq += 2;
                }
                if !found { stats[0] += 1; continue; }
                let lifted: Vec<i128> = av.iter().map(|&x| qq * x + m).collect();
                let mut v: Vec<i128> = p.clone(); v.extend(lifted.iter());
                // pairwise coprime check
                let mut pc = true; for i in 0..v.len() { for j in i+1..v.len() { if gcd(v[i], v[j]) != 1 { pc = false; } } }
                if !pc { stats[0] += 1; continue; }
                let g = match ml_ge(&v, del) { Some(b) => b, None => { stats[10] += 1; continue; } };
                // completeness premise: ML(A) >= del + margin (margin 1/50); soundness: g => ML(A) >= del - m*eta
                let yes_premise = le(q(del.n * 50 + del.d, del.d * 50), mla);
                let sound_bound = q(del.n * meta.d - meta.n * del.d, del.d * meta.d);
                if yes_premise { stats[1] += 1; if !g { stats[2] += 1; println!("COMPLETENESS VIOLATION A={:?} ML={}/{}", av, mla.n, mla.d); } }
                if g { stats[3] += 1; if lt(mla, sound_bound) { stats[4] += 1; println!("SOUNDNESS VIOLATION A={:?} ML={}/{}", av, mla.n, mla.d); } }
                if lt(mla, sound_bound) { stats[5] += 1; }
                // control 1: drop P
                match ml_ge(&lifted, del) { Some(g1) => { if g1 && lt(mla, sound_bound) { stats[6] += 1; } } None => { stats[11] += 1; } }
                // control 2: lift with e=1 instead of m (and P kept)
                let lift1: Vec<i128> = av.iter().map(|&x| qq * x + 1).collect();
                let mut v2 = p.clone(); v2.extend(lift1.iter());
                if let Some(g2) = ml_ge(&v2, del) { if g2 != (le(del, mla)) { stats[7] += 1; } }
                if g != le(del, mla) { stats[8] += 1; }
                stats[9] += 1;
            }
            println!("capped_main={} capped_ctrl1={} instances={} noncoprime_skipped={} yes_premise={} compl_viol={} G_true={} sound_viol={} base_no(ML<del-m*eta)={} ctrl_noP_flips={} ctrl_e1_answer_differs={} G_differs_from[ML(A)>=del]={}",
                stats[10], stats[11], stats[9], stats[0], stats[1], stats[2], stats[3], stats[4], stats[5], stats[6], stats[7], stats[8]);
        }
        "allshift" | "anchors" => {
            let tolden = if a[1] == "allshift" { pi(3) } else { pi(3) };
            let sets: Vec<Vec<i128>> = if a[1] == "allshift" {
                a[2].split(';').map(|s| s.split(',').map(|x| x.parse::<i128>().unwrap()).collect()).collect()
            } else { (2..=pi(2)).map(|aa| { let mut v: Vec<i128> = (1..aa as i128).collect(); v.push(2 * aa as i128); v }).collect() };
            for v in sets { allshift(&v, tolden); }
        }
        _ => panic!("mode"),
    }
}

// f(s) exact: s_i = sig_i / D. returns max_t min_i ||t v_i + s_i||
fn f_shift(v: &[i128], sig: &[i128], dd: i128) -> Q {
    let n = v.len(); let mut best = q(0, 1);
    for i in 0..n { for j in i..n {
        let s = v[i] + v[j];
        // t = (K*D - sig_i - sig_j) / (D*s), K = 0..s-1
        for kk in 0..s {
            let tn = kk * dd - sig[i] - sig[j]; let td = dd * s;
            let mut mn = q(1, 2);
            for l in 0..n { // t v_l + s_l = (tn v_l + sig_l * s) / td
                let x = tn.checked_mul(v[l]).unwrap() + sig[l].checked_mul(s).unwrap();
                let d = dist(x, td); if lt(d, mn) { mn = d; if le(mn, best) { break; } }
            }
            if lt(best, mn) { best = mn; }
        }
    } }
    best
}
fn allshift(v: &[i128], tolden: i128) {
    let n = v.len(); let dim = n - 1;
    let ml = f_shift(v, &vec![0; n], 1);
    // cells: centre c (numerators over den 2^lev*2), half-width 1/2^(lev+1)
    let mut stack: Vec<(Vec<i128>, u32)> = vec![(vec![1; dim], 0)]; // centre = c/2^(lev+1)
    let mut ub = ml; let mut ubw: Vec<i128> = vec![0; dim]; let mut ubd = 1i128;
    let mut lb_fail = q(1, 2); let mut cells = 0u64; let tol = q(1, tolden);
    let mut lbmin = q(1, 2);
    while let Some((c, lev)) = stack.pop() {
        cells += 1;
        let dd: i128 = 1i128 << (lev + 1);
        let mut sig = vec![0i128]; sig.extend(c.iter());
        let fc = f_shift(v, &sig, dd);
        if lt(fc, ub) { ub = fc; ubw = c.clone(); ubd = dd; }
        let h = q(1, dd);
        let low = q(fc.n * h.d - h.n * fc.d, fc.d * h.d);
        // prune if low >= ub - tol
        let target = q(ub.n * tol.d - tol.n * ub.d, ub.d * tol.d);
        if le(target, low) { if lt(low, lbmin) { lbmin = low; } continue; }
        if lev >= 22 || cells > 40_000_000 { if lt(low, lb_fail) { lb_fail = low; } if lt(low, lbmin) { lbmin = low; } continue; }
        for mask in 0..(1u32 << dim) {
            let cc: Vec<i128> = (0..dim).map(|k| 2 * c[k] + if mask >> k & 1 == 1 { 1 } else { -1 }).collect();
            stack.push((cc, lev + 1));
        }
    }
    println!("V={:?} ML={}/{} MLforall_UB={}/{} (={:.6}) at s=(0,{:?})/{} certified_LB={:.6} cells={} UB==ML:{}",
        v, ml.n, ml.d, ub.n, ub.d, ub.n as f64 / ub.d as f64, ubw, ubd, lbmin.n as f64 / lbmin.d as f64, cells, ub.n == ml.n && ub.d == ml.d);
}
