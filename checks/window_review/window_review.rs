// hostile review of the earlier run (window theorem). Own code. Exact integer arithmetic (i128, overflow checks on).
// Modes: crit N SEED CTRL | gadget N SEED CTRL | cover N SEED | w12 AMAX | barrier N SEED CTRL | eth
use std::env;

type I = i128;

fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn lcm(a: I, b: I) -> I { a / gcd(a, b) * b }
fn modp(a: I, m: I) -> I { ((a % m) + m) % m }
fn cres(x: I, n: I) -> I { let r = modp(x, n); if 2 * r > n { r - n } else { r } }
fn ceil_div(a: I, b: I) -> I { -((-a).div_euclid(b)) }
fn egcd(a: I, b: I) -> (I, I, I) { if b == 0 { (a, 1, 0) } else { let (g, x, y) = egcd(b, a % b); (g, y, x - (a / b) * y) } }
fn inv(a: I, m: I) -> I { if m == 1 { return 0; } let (g, x, _) = egcd(modp(a, m), m); assert!(g == 1); modp(x, m) }
fn is_prime(n: I) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }
fn phi(n: I) -> I { (1..=n).filter(|&k| gcd(k, n) == 1).count() as I }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 >> 12; self.0 ^= self.0 << 25; self.0 ^= self.0 >> 27; self.0.wrapping_mul(0x2545F4914F6CDD1D) }
    fn range(&mut self, lo: I, hi: I) -> I { lo + (self.next() % ((hi - lo + 1) as u64)) as I } // inclusive
    fn pick<T: Copy>(&mut self, v: &[T]) -> T { v[(self.next() % v.len() as u64) as usize] }
}

// exact: exists t in R/Z with dist(t v) >= p/d for all v in V ?  (left endpoint argument: t=(k+delta)/v)
fn feasible(v: &[I], p: I, d: I) -> bool {
    let mut vs: Vec<I> = v.to_vec(); vs.sort(); vs.dedup(); vs.reverse();
    for &vv in &vs {
        for k in 0..vv {
            let num = k * d + p; let big = vv * d; let mut ok = true;
            for &u in &vs {
                let x = (u * num) % big; let m = x.min(big - x);
                if m * d < p * big { ok = false; break; }
            }
            if ok { return true; }
        }
    }
    false
}
fn anchor(a: I) -> Vec<I> { let mut v: Vec<I> = (1..a).collect(); v.push(2 * a); v }

fn crit(n: usize, seed: u64, ctrl: u32) {
    let mut rng = Rng(seed | 1);
    let (mut cnt, mut yes, mut no, mut qw) = (0usize, 0usize, 0usize, 0usize);
    let (mut mm_dec, mut mm_up, mut mm_per, mut mm_cnt, mut mm_bnd, mut maxcl) = (0, 0, 0, 0, 0, 0);
    while cnt < n {
        let l = rng.pick(&[6 as I, 10, 12, 15, 18, 20, 30]);
        let a = rng.range(4, 14); let q = 2 * a + 1;
        if gcd(q, l) != 1 { continue; }
        let mut base: Vec<I> = anchor(a);
        let mut pset: Vec<I> = vec![];
        for _ in 0..rng.range(0, 2) { let v = rng.range(a, 4 * a); if base.contains(&v) || pset.contains(&v) { continue; } let r = (2 * v) % q; if r == 0 || r == 1 || r == q - 1 { continue; } pset.push(v); }
        base.extend(pset.iter());
        let mut w: Vec<I> = vec![];
        for _ in 0..rng.range(1, 7) {
            let x = if rng.next() % 4 == 0 { q * rng.range(1, 2 * l) } else { rng.range(1, 4 * q * l) };
            if x % l == 0 || w.contains(&x) { continue; } w.push(x);
        }
        if w.is_empty() { continue; }
        if w.iter().any(|&x| x % q == 0) { qw += 1; }
        let mut v: Vec<I> = base.iter().map(|&b| b * l).collect(); v.extend(w.iter());
        let maxv = *v.iter().max().unwrap();
        let dec = feasible(&v, 2, q);
        let dec_up = feasible(&v, 4 * maxv + 1, 2 * q * maxv); // level 2/q + 1/(2 q maxV)
        let off = if ctrl == 1 { 1 } else { 2 };
        let scan_ok = (0..l).any(|m| w.iter().all(|&x| cres(x * (off + q * m), q * l).abs() >= 2 * l));
        if dec != scan_ok { mm_dec += 1; }
        if dec_up { mm_up += 1; }
        if dec { yes += 1 } else { no += 1 }
        for &x in &w {
            let d = gcd(x, l); let lm = l / d;
            let kill = |m: I| cres(x * (off + q * m), q * l).abs() < 2 * l;
            if !(0..l).all(|m| kill(m) == kill(m + lm)) { mm_per += 1; }
            let c = (0..lm).filter(|&m| kill(m)).count() as I;
            let f = (-2 * l + 1..=2 * l - 1).filter(|&u| modp(u - 2 * x, q * d) == 0).count() as I;
            if c != f { mm_cnt += 1; }
            let bound = if ctrl == 2 { (4 * l) / (q * d) } else { ceil_div(4 * l, q * d) };
            if c > bound { mm_bnd += 1; }
            if c > maxcl { maxcl = c; }
        }
        cnt += 1;
    }
    println!("crit N={} ctrl={} yes={} no={} withq|w={} maxclasses_per_speed={} | mismatch: decider_vs_scan={} ML>2/q={} kill_not_periodic={} count_formula={} bound_violated={}", n, ctrl, yes, no, qw, maxcl, mm_dec, mm_up, mm_per, mm_cnt, mm_bnd);
}

fn covers_brute(s: &[(I, I)]) -> bool {
    let mut m = 1; for &(_, q) in s { m = lcm(m, q); }
    (0..m).all(|x| s.iter().any(|&(r, q)| modp(x - r, q) == 0))
}

fn gadget(n: usize, seed: u64, ctrl: u32) {
    let mut rng = Rng(seed | 1);
    let (mut cnt, mut cov, mut ncov) = (0usize, 0usize, 0usize);
    let (mut mm_kill, mut mm_dec, mut mm_gap, mut skipped) = (0, 0, 0, 0);
    while cnt < n {
        let l = if rng.next() % 12 == 0 { 60 } else { rng.pick(&[12 as I, 18, 20, 24, 30, 36]) };
        let divs: Vec<I> = (2..=l).filter(|d| l % d == 0).collect();
        let mut s: Vec<(I, I)> = vec![];
        if rng.next() % 2 == 0 {
            // covering-ish: classes mod d0, some split, maybe one dropped
            let d0 = rng.pick(&divs);
            for r in 0..d0 { s.push((r, d0)); }
            for _ in 0..rng.range(0, 3) {
                let i = rng.range(0, s.len() as I - 1) as usize; let (r, q0) = s[i];
                let ps: Vec<I> = divs.iter().cloned().filter(|&d| d % q0 == 0 && d > q0).collect();
                if ps.is_empty() { continue; }
                let nd = rng.pick(&ps); let f = nd / q0; s.remove(i);
                for j in 0..f { s.push((r + q0 * j, nd)); }
            }
            if rng.next() % 2 == 0 { let i = rng.range(0, s.len() as I - 1) as usize; s.remove(i); }
        } else {
            for _ in 0..rng.range(1, 9) { let d = rng.pick(&divs); s.push((rng.range(0, d - 1), d)); }
        }
        s.sort(); s.dedup();
        if s.is_empty() || s.len() > 14 { skipped += 1; continue; }
        let maxq = s.iter().map(|x| x.1).max().unwrap();
        let mut q = 2 * maxq + 1; let lo = if ctrl == 2 { 2 * maxq + 1 } else { 3 * maxq };
        if ctrl != 2 { q = lo.max(9); }
        while !(is_prime(q) && l % q != 0 && q >= 9) { q += 1; if ctrl == 2 && q >= 3 * maxq { break; } }
        if ctrl == 2 { if q >= 3 * maxq || !(is_prime(q) && l % q != 0 && q >= 9) { skipped += 1; continue; } }
        else if rng.next() % 3 == 0 { q += 1; while !(is_prime(q) && l % q != 0) { q += 1; } }
        let a = (q - 1) / 2; if a < 4 { continue; }
        let mut ws: Vec<I> = vec![];
        for &(rho, qq) in &s {
            let g = gcd(rho, qq); // rho in [0,qq): gcd(0,qq)=qq
            let u = (1..qq).filter(|&u| gcd(u, qq) == 1 && modp(u * rho - g, qq) == 0).next().expect("unit");
            let mut base = (g * ((q + 1) / 2)) % q; if ctrl == 1 { base = (base + 1) % q; }
            let c = (0..qq).map(|j| base + q * j).filter(|&c| c >= 1 && c % qq == u % qq).next().expect("c");
            ws.push(c * l / qq);
        }
        let mut chk = ws.clone(); chk.sort(); chk.dedup(); if chk.len() != ws.len() { skipped += 1; continue; }
        let mut v: Vec<I> = anchor(a).iter().map(|&b| b * l).collect();
        for _ in 0..rng.range(0, 2) { let x = rng.range(a, 4 * a); if anchor(a).contains(&x) { continue; } let r = (2 * x) % q; if r == 0 || r == 1 || r == q - 1 { continue; } v.push(x * l); }
        v.extend(ws.iter());
        let covered = covers_brute(&s);
        // kill sets
        for (i, &(rho, qq)) in s.iter().enumerate() {
            for m in 0..l { let killed = cres(ws[i] * (2 + q * m), q * l).abs() < 2 * l; let exp = modp(2 + q * m - rho, qq) == 0; if killed != exp { mm_kill += 1; } }
        }
        let dec = feasible(&v, 2, q);
        if dec == covered { mm_dec += 1; }
        if covered {
            cov += 1;
            if feasible(&v, 8 * q - 1, 4 * q * q) { mm_gap += 1; } // level 2/q - 1/(4q^2)
        } else { ncov += 1; }
        cnt += 1;
    }
    println!("gadget N={} ctrl={} covering={} noncovering={} skipped={} | mismatch: killset_entries={} decision(ML>=2/q <=> noncover)={} gap_violation(covering but feasible at 2/q-1/4q^2)={}", n, ctrl, cov, ncov, skipped, mm_kill, mm_dec, mm_gap);
}

// ---------- coverage: brute / inclusion-exclusion / elimination ----------
fn ie(s: &[(I, I)]) -> (bool, u64) {
    let mut m = 1; for &(_, q) in s { m = lcm(m, q); }
    let mut acc: I = m; let mut nodes = 0u64;
    fn rec(s: &[(I, I)], i: usize, r: I, md: I, size: u32, m: I, acc: &mut I, nodes: &mut u64) {
        for j in i..s.len() {
            let (rj, qj) = s[j]; let g = gcd(md, qj);
            if modp(rj - r, g) != 0 { continue; }
            let q2 = qj / g; let t = modp(((rj - r) / g) * inv(md / g, q2), q2);
            let nr = r + md * t; let nm = md / g * qj;
            *nodes += 1;
            let term = m / nm; if (size + 1) % 2 == 1 { *acc -= term } else { *acc += term }
            rec(s, j + 1, modp(nr, nm), nm, size + 1, m, acc, nodes);
        }
    }
    rec(s, 0, 0, 1, 0, m, &mut acc, &mut nodes);
    (acc == 0, nodes)
}
fn small_primes(upto: I) -> Vec<I> { (2..=upto).filter(|&p| is_prime(p)).collect() }
// variant 0 correct rule; 1 off-by-one (<=p); 2 count-based
fn elim(s0: &[(I, I)], variant: u32) -> (bool, usize, I) {
    let mut s: Vec<(I, I)> = s0.to_vec(); let r0 = s.len() as I; let ps = small_primes(r0.max(2));
    loop {
        let mut changed = false;
        for &p in &ps {
            let idx: Vec<usize> = (0..s.len()).filter(|&i| s[i].1 % p == 0).collect();
            if idx.is_empty() { continue; }
            let mut res: Vec<I> = idx.iter().map(|&i| modp(s[i].0, p)).collect(); res.sort(); res.dedup();
            let cond = match variant { 0 => (res.len() as I) < p, 1 => (res.len() as I) <= p, _ => (idx.len() as I) < p };
            if cond { let keep: Vec<(I, I)> = (0..s.len()).filter(|i| !idx.contains(i)).map(|i| s[i]).collect(); s = keep; changed = true; }
        }
        // classes with a prime factor > r0 : deleted (rule applies to that prime, <= r0 classes meet it)
        let before = s.len();
        s.retain(|&(_, q)| { let mut rem = q; for &p in &ps { while rem % p == 0 { rem /= p; } } rem == 1 });
        if s.len() != before { changed = true; }
        if !changed { break; }
    }
    if s.is_empty() { return (false, 0, 1); }
    let mut m = 1; for &(_, q) in &s { m = lcm(m, q); }
    let live = ps.iter().filter(|&&p| m % p == 0).count();
    (covers_brute(&s), live, m)
}
fn cover(n: usize, seed: u64) {
    let mut rng = Rng(seed | 1);
    let prs: [I; 6] = [2, 3, 5, 7, 11, 13];
    let (mut cov, mut tot, mut mm_ie, mut mm_el, mut mm_c, mut ctl_off, mut ctl_nsf, mut bound_viol, mut maxlive, mut nodes_max) = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0u64);
    let mut ctl_nsf_n = 0;
    for it in 0..n {
        let sqfree = it % 5 != 4; // 20% non-squarefree controls
        let mut s: Vec<(I, I)> = vec![];
        let rt = rng.range(2, 30) as usize;
        if sqfree {
            if rng.next() % 3 != 0 {
                let p0 = rng.pick(&prs); for r in 0..p0 { s.push((r, p0)); }
                let mut guard = 0;
                while s.len() < rt && guard < 200 {
                    guard += 1;
                    let i = rng.range(0, s.len() as I - 1) as usize; let (r, q0) = s[i];
                    let om = prs.iter().filter(|&&p| q0 % p == 0).count(); if om >= 3 { continue; }
                    let p = rng.pick(&prs); if q0 % p == 0 { continue; }
                    s.remove(i); for j in 0..p { s.push((r + q0 * j, q0 * p)); }
                }
                match rng.next() % 3 { 0 => {}, 1 => { let i = rng.range(0, s.len() as I - 1) as usize; s.remove(i); }, _ => { let i = rng.range(0, s.len() as I - 1) as usize; let (r, q) = s[i]; s[i] = (modp(r + rng.range(1, q.max(2) - 1), q), q); } }
            } else {
                for _ in 0..rt { let k = rng.range(1, 3); let mut q = 1; for _ in 0..k { let p = rng.pick(&prs); if q % p != 0 { q *= p; } } s.push((rng.range(0, q - 1), q)); }
            }
        } else {
            // non-squarefree moduli over 2,3,5 powers
            for _ in 0..rt { let q = rng.pick(&[4 as I, 8, 9, 12, 18, 25, 6, 10, 15, 20, 27, 36]); s.push((rng.range(0, q - 1), q)); }
            // add a covering core to get some covers: all residues mod 4 split
            if rng.next() % 2 == 0 { s.clear(); for r in 0..2 { s.push((r, 2)); } let i = rng.range(0, 1) as usize; let (r, q0) = s[i]; s.remove(i); for j in 0..2 { s.push((r + q0 * j, 4)); } }
        }
        s.sort(); s.dedup(); if s.is_empty() { continue; }
        let mut m = 1; for &(_, q) in &s { m = lcm(m, q); } if m > 40000 { continue; }
        let truth = covers_brute(&s);
        let (iev, nodes) = ie(&s); if nodes > nodes_max { nodes_max = nodes; }
        let (e0, live, prod) = elim(&s, 0);
        let (e1, _, _) = elim(&s, 1);
        let (e2, _, _) = elim(&s, 2);
        tot += 1; if truth { cov += 1 }
        if iev != truth { mm_ie += 1; }
        if sqfree {
            if e0 != truth { mm_el += 1; }
            if e2 != truth { mm_c += 1; }
            if e1 != truth { ctl_off += 1; }
            // bound: live < sqrt(2kR), prod <= R^live
            let k = s.iter().map(|&(_, q)| prs.iter().filter(|&&p| q % p == 0).count() as I).max().unwrap();
            let r = s.len() as I;
            if (live as I) * (live as I) >= 2 * k * r { bound_viol += 1; }
            let mut pw: I = 1; let mut ok = true; for _ in 0..live { pw = pw.saturating_mul(r); } if prod > pw { ok = false; }
            if !ok { bound_viol += 1; }
            if live > maxlive { maxlive = live; }
        } else { ctl_nsf_n += 1; if e0 != truth { ctl_nsf += 1; } }
    }
    println!("cover N={} covering={} | IE mismatches={} | elim(correct) mismatches(squarefree)={} count-based-variant mismatches={} bound violations(live^2<2kR, prod<=R^live)={} maxlive={} maxIEnodes={} | CONTROLS: off-by-one rule wrong on {} squarefree systems; correct rule applied to NON-squarefree wrong on {} of {}", tot, cov, mm_ie, mm_el, mm_c, bound_viol, maxlive, nodes_max, ctl_off, ctl_nsf, ctl_nsf_n);
}

fn tight(v: &[I]) -> (bool, i32) { // (tight?, cmp of ML vs 1/(n+1): -1 below, 0 equal, 1 above)
    let n = v.len() as I; let maxv = *v.iter().max().unwrap();
    let ge = feasible(v, 1, n + 1);
    let gt = feasible(v, 2 * maxv + 1, (n + 1) * 2 * maxv);
    (ge && !gt, if !ge { -1 } else if gt { 1 } else { 0 })
}
fn w12(amax: I) {
    // controls
    for n in 2..=12 { let v: Vec<I> = (1..=n).collect(); let (t, _) = tight(&v); assert!(t, "control [n] must be tight n={}", n); }
    let mut ctl_bad = 0;
    for a in 4..=30 { let v = anchor(a); let (t, c) = tight(&v); if t || c != 1 { ctl_bad += 1; } let q = 2 * a + 1; assert!(feasible(&v, 2, q) && !feasible(&v, 4 * 2 * a + 1, 2 * q * 2 * a)); }
    println!("w12 controls: [n] tight for n=2..12 OK; A_a (a=4..30) ML=2/q exactly and > 1/(a+1): violations={}", ctl_bad);
    let mut tights = vec![]; let mut below = vec![];
    for a in 4..=amax {
        let mut v = anchor(a); v.push(a + 1);
        let (t, c) = tight(&v); if c < 0 { below.push(a); }
        if t { tights.push(a); }
    }
    println!("w12 A_a u {{a+1}} tight for a in {:?} (range 4..={}); ML below 1/(n+1) (would refute LRC) for {:?}", tights, amax, below);
    let ok6 = (4..=amax).all(|a| (tights.contains(&a)) == (a % 6 == 0));
    println!("w12 tight <=> a = 0 mod 6 over range: {}", ok6);
    // single tightening speed x <= 4a for a<=24
    let mut report = vec![];
    for a in 4..=24.min(amax) {
        let base = anchor(a); let mut xs = vec![];
        for x in 1..=4 * a { if base.contains(&x) { continue; } let mut v = base.clone(); v.push(x); if tight(&v).0 { xs.push(x); } }
        report.push((a, xs));
    }
    println!("w12 single tightening speeds x<=4a (a<=24): {:?}", report.iter().filter(|r| !r.1.is_empty()).collect::<Vec<_>>());
    println!("w12 a with no tightening x: {:?}", report.iter().filter(|r| r.1.is_empty()).map(|r| r.0).collect::<Vec<_>>());
}

fn barrier(n: usize, seed: u64, ctrl: u32) {
    let mut rng = Rng(seed | 1);
    let (mut cnt, mut good, mut viol, mut notgood) = (0usize, 0usize, 0usize, 0usize);
    while cnt < n {
        let m = rng.range(3, 12); let l = rng.range(1, 6);
        let mut a: Vec<I> = vec![];
        for _ in 0..rng.range(1, 6) { let b = rng.range(1, 3 * m); if ctrl == 0 && b % m == 0 { continue; } if !a.contains(&b) { a.push(b); } }
        if a.is_empty() { continue; }
        if ctrl == 1 && !a.iter().any(|b| b % m == 0) { let b = m * rng.range(1, 3); if !a.contains(&b) { a.push(b); } }
        let mut w: Vec<I> = vec![];
        for _ in 0..rng.range(0, 6) { let x = rng.range(1, 6 * m * l); if x % (m * l) == 0 || w.contains(&x) { continue; } w.push(x); }
        let mut v: Vec<I> = a.iter().map(|&b| b * l).collect(); v.extend(w.iter()); v.sort(); v.dedup();
        // sum of U(m_w,M)/phi(m_w) over m_w > M as exact fraction
        let (mut sn, mut sd): (I, I) = (0, 1);
        for &x in &w {
            let mw = m * l / gcd(x, m * l); if mw <= m { continue; }
            let u = (1..mw).filter(|&r| gcd(r, mw) == 1 && cres(r, mw).abs() * m < mw).count() as I;
            let ph = phi(mw); let g = gcd(u, ph); let (un, ud) = (u / g.max(1), ph / g.max(1));
            sn = sn * ud + un * sd; sd *= ud; let g2 = gcd(sn, sd).max(1); sn /= g2; sd /= g2;
        }
        let sum_lt1 = sn < sd;
        if !sum_lt1 { notgood += 1; cnt += 1; continue; }
        good += 1;
        if !feasible(&v, 1, m) { viol += 1; }
        cnt += 1;
    }
    println!("barrier N={} ctrl={} instances_with_sum<1={} (others {}) | violations of ML>=1/M: {}", n, ctrl, good, notgood, viol);
}

fn eth() {
    // numerics for the accounting (floats: illustration only, no claim rests on them)
    let lim = 40_000_000usize; let mut sv = vec![true; lim + 1]; sv[0] = false; sv[1] = false;
    let mut i = 2; while i * i <= lim { if sv[i] { let mut j = i * i; while j <= lim { sv[j] = false; j += i; } } i += 1; }
    let primes: Vec<u64> = (3..=lim).filter(|&k| sv[k]).map(|k| k as u64).collect(); // odd primes
    println!("nu | p_nu | R=sum(p_i-2)+10nu | R/(nu^2 ln nu) | sqrt(R/ln R)/nu | log2(a)/nu for r=(log2 n)^2*loglog n (g=1) | same with g=log2log2log2... (x loglog x) | same with g=loglog");
    for &nu in &[10usize, 100, 1000, 10000, 100000, 1000000] {
        if nu > primes.len() { break; }
        let p = primes[nu - 1]; let s: u64 = primes[..nu].iter().map(|&x| x - 2).sum(); let r = (s + 10 * nu as u64) as f64;
        let nf = nu as f64;
        let solve = |g: &dyn Fn(f64) -> f64| -> f64 { // smallest x=log2 a with x^2 * log2(x) * g(x) >= r
            let (mut lo, mut hi) = (4.0f64, 1e9f64);
            for _ in 0..200 { let mid = 0.5 * (lo + hi); if mid * mid * mid.log2() * g(mid) >= r { hi = mid } else { lo = mid } }
            hi };
        let x1 = solve(&|_x| 1.0);
        let x2 = solve(&|x| (x.log2()).log2().max(1.0));
        let x3 = solve(&|x| x.log2());
        println!("{} | {} | {} | {:.3} | {:.3} | {:.3} | {:.3} | {:.3}", nu, p, r as u64, r / (nf * nf * nf.ln()), (r / r.ln()).sqrt() / nf, x1 / nf, x2 / nf, x3 / nf);
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let p = |i: usize| -> u64 { a[i].parse().unwrap() };
    match a[1].as_str() {
        "crit" => crit(p(2) as usize, p(3), p(4) as u32),
        "gadget" => gadget(p(2) as usize, p(3), p(4) as u32),
        "cover" => cover(p(2) as usize, p(3)),
        "w12" => w12(p(2) as I),
        "barrier" => barrier(p(2) as usize, p(3), p(4) as u32),
        "eth" => eth(),
        _ => panic!("mode"),
    }
}
