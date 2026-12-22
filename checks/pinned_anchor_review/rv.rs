// own exact code. i128 with checked arithmetic (overflow => panic "OVERFLOW"), no floats in claims.
use std::panic;

type I = i128;
fn gcd(mut a: I, mut b: I) -> I { a = a.abs(); b = b.abs(); while b != 0 { let t = a % b; a = b; b = t; } a }
fn mul(a: I, b: I) -> I { a.checked_mul(b).expect("OVERFLOW") }
fn add(a: I, b: I) -> I { a.checked_add(b).expect("OVERFLOW") }

#[derive(Clone, Copy, Debug)]
struct F { n: I, d: I }
impl F {
    fn new(n: I, d: I) -> F {
        assert!(d != 0);
        let (mut n, mut d) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd(n, d);
        if g > 1 { n /= g; d /= g; }
        F { n, d }
    }
    fn int(n: I) -> F { F { n, d: 1 } }
    fn add(self, o: F) -> F { let g = gcd(self.d, o.d); let l = mul(self.d / g, o.d); F::new(add(mul(self.n, l / self.d), mul(o.n, l / o.d)), l) }
    fn sub(self, o: F) -> F { self.add(F { n: -o.n, d: o.d }) }
    fn mulf(self, o: F) -> F { F::new(mul(self.n, o.n), mul(self.d, o.d)) }
    fn divi(self, k: I) -> F { F::new(self.n, mul(self.d, k)) }
    fn muli(self, k: I) -> F { F::new(mul(self.n, k), self.d) }
    fn cmp(&self, o: &F) -> std::cmp::Ordering { mul(self.n, o.d).cmp(&mul(o.n, self.d)) }
    fn le(&self, o: &F) -> bool { self.cmp(o) != std::cmp::Ordering::Greater }
    fn lt(&self, o: &F) -> bool { self.cmp(o) == std::cmp::Ordering::Less }
    fn eq(&self, o: &F) -> bool { self.cmp(o) == std::cmp::Ordering::Equal }
    fn max(self, o: F) -> F { if self.cmp(&o) == std::cmp::Ordering::Less { o } else { self } }
    fn min(self, o: F) -> F { if self.cmp(&o) == std::cmp::Ordering::Greater { o } else { self } }
    fn floor(&self) -> I { self.n.div_euclid(self.d) }
}
type Iv = (F, F);

fn fl_div(a: I, b: I) -> I { a.div_euclid(b) }

// set { t in [0,1] : ||t v|| >= delta }, delta <= 1/2
fn s_speed(v: I, delta: F) -> Vec<Iv> {
    let mut r = Vec::with_capacity(v as usize);
    for k in 0..v {
        let lo = F::int(k).add(delta).divi(v);
        let hi = F::int(k + 1).sub(delta).divi(v);
        if lo.le(&hi) { r.push((lo, hi)); }
    }
    r
}
fn intersect(a: &[Iv], b: &[Iv]) -> Vec<Iv> {
    let (mut i, mut j) = (0, 0);
    let mut r = Vec::new();
    while i < a.len() && j < b.len() {
        let lo = a[i].0.max(b[j].0);
        let hi = a[i].1.min(b[j].1);
        if lo.le(&hi) { r.push((lo, hi)); }
        if a[i].1.lt(&b[j].1) { i += 1; } else { j += 1; }
    }
    r
}
// {t in [x,y]: ||w t|| >= delta}
fn restricted(x: F, y: F, w: I, delta: F) -> Vec<Iv> {
    let k0 = fl_div(mul(x.n, w), x.d);
    let k1 = fl_div(mul(y.n, w), y.d);
    let mut r = Vec::new();
    let mut k = k0;
    while k <= k1 {
        let lo = F::int(k).add(delta).divi(w).max(x);
        let hi = F::int(k + 1).sub(delta).divi(w).min(y);
        if lo.le(&hi) { r.push((lo, hi)); }
        k += 1;
    }
    r
}
fn refine(set: Vec<Iv>, w: I, delta: F) -> Vec<Iv> {
    let mut out = Vec::new();
    for (x, y) in set { out.extend(restricted(x, y, w, delta)); }
    out
}
// D1: feasible set over full V (speeds), refinement; start from [0,1]
fn feasible_full(v: &[I], delta: F) -> Vec<Iv> {
    let mut sp: Vec<I> = v.to_vec();
    sp.sort();
    let mut cur: Vec<Iv> = vec![(F::int(0), F::int(1))];
    // first the largest as full set, rest by intersect with s_speed when cur small else refine
    for w in sp {
        if cur.is_empty() { break; }
        cur = refine(cur, w, delta);
    }
    cur
}
fn d1(v: &[I], delta: F) -> bool { !feasible_full(v, delta).is_empty() }

// D2: speeds = L*b (b in anchor) plus others (not nec. multiples)
fn feasible_anchor(anchor: &[I], delta: F) -> Vec<Iv> {
    let mut cur: Vec<Iv> = vec![(F::int(0), F::int(1))];
    let mut a: Vec<I> = anchor.to_vec();
    a.sort();
    for b in a { if cur.is_empty() { break; } cur = refine(cur, b, delta); }
    cur
}
fn d2(l: I, anchor: &[I], others: &[I], delta: F) -> bool {
    let fa = feasible_anchor(anchor, delta);
    d2fa(&fa, l, others, delta)
}
fn d2fa(fa: &[Iv], l: I, others: &[I], delta: F) -> bool {
    for &(al, be) in fa {
        for j in 0..l {
            let x = al.add(F::int(j)).divi(l);
            let y = be.add(F::int(j)).divi(l);
            let mut cur = vec![(x, y)];
            for &w in others {
                cur = refine(cur, w, delta);
                if cur.is_empty() { break; }
            }
            if !cur.is_empty() { return true; }
        }
    }
    false
}
// D3: brute force over contact times k/(v+v'); returns ML as F and list of argmax times (mod 1) if want
fn ml_brute(v: &[I]) -> F {
    let mut best = F::int(0);
    let mut sums: Vec<I> = Vec::new();
    for i in 0..v.len() { for j in i..v.len() { sums.push(v[i] + v[j]); } }
    sums.sort(); sums.dedup();
    for s in sums {
        for k in 1..s {
            let mut mn = s; // numerator over s
            let mut ok = true;
            for &w in v {
                let r = mul(k, w) % s;
                let m = r.min(s - r);
                if m < mn { mn = m; }
                // prune: if mn/s <= best
                if mul(mn, best.d) <= mul(best.n, s) { ok = false; break; }
            }
            if ok { best = F::new(mn, s); }
        }
    }
    best
}
fn argmax_times(v: &[I], ml: F) -> Vec<F> {
    let mut res: Vec<F> = Vec::new();
    let mut sums: Vec<I> = Vec::new();
    for i in 0..v.len() { for j in i..v.len() { sums.push(v[i] + v[j]); } }
    sums.sort(); sums.dedup();
    for s in sums {
        for k in 1..s {
            let mut mn = s;
            for &w in v { let r = mul(k, w) % s; let m = r.min(s - r); if m < mn { mn = m; } }
            if F::new(mn, s).eq(&ml) {
                let t = F::new(k, s);
                if !res.iter().any(|x| x.eq(&t)) { res.push(t); }
            }
        }
    }
    res
}
fn primes_below(n: I) -> Vec<I> { (2..n).filter(|&p| (2..p).take_while(|d| d * d <= p).all(|d| p % d != 0)).collect() }

// ---------------------------------------------------------------- pinning
fn a_set(a: I) -> Vec<I> { let mut v: Vec<I> = (1..a).collect(); v.push(2 * a); v }

fn pin_mode(alo: I, ahi: I, brute_max: I) {
    for a in alo..=ahi {
        let q = 2 * a + 1;
        let lam = F::new(2, q);
        let av = a_set(a);
        // F(lam)
        let f0 = feasible_anchor(&av, lam);
        let want = [F::new(2, q), F::new(q - 2, q)];
        let f0_ok = f0.len() == 2 && f0.iter().zip(want.iter()).all(|(iv, w)| iv.0.eq(w) && iv.1.eq(w));
        // nothing above lam: F(lam + 1/(10 q^3)) empty
        let above = feasible_anchor(&av, lam.add(F::new(1, 10 * q * q * q)));
        // epsilon below bound
        let eps = F::new(1, (a + 1) * q + 1);
        let fe = feasible_anchor(&av, lam.sub(eps));
        let w1 = (F::new(2, q).sub(eps), F::new(2, q).add(eps.divi(2 * a)));
        let w2 = (F::new(q - 2, q).sub(eps.divi(2 * a)), F::new(q - 2, q).add(eps));
        let inside = fe.iter().all(|iv| (w1.0.le(&iv.0) && iv.1.le(&w1.1)) || (w2.0.le(&iv.0) && iv.1.le(&w2.1)));
        // at the excluded endpoint eps0
        let eps0 = F::new(1, (a + 1) * q);
        let fe0 = feasible_anchor(&av, lam.sub(eps0));
        let sym1 = (F::new(2, q).sub(eps0), F::new(2, q).add(eps0));
        let sym2 = (F::new(q - 2, q).sub(eps0), F::new(q - 2, q).add(eps0));
        let outside = fe0.iter().filter(|iv| !((sym1.0.le(&iv.0) && iv.1.le(&sym1.1)) || (sym2.0.le(&iv.0) && iv.1.le(&sym2.1)))).count();
        // an outside point example
        let ex = fe0.iter().find(|iv| !((sym1.0.le(&iv.0) && iv.1.le(&sym1.1)) || (sym2.0.le(&iv.0) && iv.1.le(&sym2.1)))).map(|iv| (iv.0.n, iv.0.d));
        // ML brute
        let mut brute = String::from("skipped");
        if a <= brute_max {
            let ml = ml_brute(&av);
            let am = argmax_times(&av, ml);
            let am_ok = am.len() == 2 && am.iter().any(|t| t.eq(&want[0])) && am.iter().any(|t| t.eq(&want[1]));
            brute = format!("ML={}/{} eq_lambda={} argmax_is_pm2overq={}", ml.n, ml.d, ml.eq(&lam), am_ok);
        }
        println!("a={} q={} F(lam)=={{pm2/q}}:{} above_empty:{} eps_in_windows:{} (nF={}) at_eps0_outside_intervals={} ex={:?} brute:{}", a, q, f0_ok, above.is_empty(), inside, fe.len(), outside, ex, brute);
    }
}

// ---------------------------------------------------------------- reduction
#[derive(Clone, Copy, PartialEq, Debug)]
enum Ctrl { Good, NoPin, WrongC, BadPad }
struct Inst { l: I, a: I, q: I, anchor: Vec<I>, zs: Vec<I>, xs: Vec<I>, xinfo: Vec<(I, I, I)>, pads: usize }
impl Inst {
    fn others(&self) -> Vec<I> { let mut o = self.zs.clone(); o.extend(self.xs.iter()); o }
    fn full(&self) -> Vec<I> { let mut v: Vec<I> = self.anchor.iter().map(|b| b * self.l).collect(); v.extend(self.others()); v }
    fn n(&self) -> usize { self.anchor.len() + self.zs.len() + self.xs.len() }
    fn lam(&self) -> F { F::new(2, self.q) }
}
fn crt2(r1: I, m1: I, r2: I, m2: I) -> I { for u in 0..m2 { let x = r1 + m1 * u; if (x - r2).rem_euclid(m2) == 0 { return x; } } panic!("no crt") }
// clause: Vec<(var, positive)>
fn build(primes: &[I], clauses: &[Vec<(usize, bool)>], a: I, ctrl: Ctrl, pad: usize) -> Inst {
    let l: I = primes.iter().product();
    let q = 2 * a + 1;
    assert!(gcd(q, l) == 1, "q not coprime to L");
    let mut anchor: Vec<I> = (1..a).collect();
    if ctrl != Ctrl::NoPin { anchor.push(2 * a); }
    let zs: Vec<I> = primes.iter().map(|p| q * l / p).collect();
    let mut pairs: Vec<(I, I)> = Vec::new();
    for &p in primes { for rho in 3..p { pairs.push((rho, p)); } }
    for cl in clauses {
        let mut rho = 0; let mut m = 1;
        for &(v, pos) in cl {
            let p = primes[v];
            let r = if pos { 1 } else { 2 };
            if m == 1 { rho = r; m = p; } else { rho = crt2(rho, m, r, p) % (m * p); m *= p; }
        }
        pairs.push((rho, m));
    }
    pairs.sort(); pairs.dedup();
    let mut xs = Vec::new(); let mut xinfo = Vec::new();
    for &(rho, qq) in &pairs {
        let base = match ctrl { Ctrl::WrongC => (q + 3) / 2, _ => (q + 1) / 2 };
        let mut c = -1;
        for u in 0..qq { let cand = base + q * u; if (cand * rho - 1).rem_euclid(qq) == 0 { c = cand; break; } }
        assert!(c > 0 && c < q * qq);
        xs.push(c * l / qq);
        xinfo.push((rho, qq, c));
    }
    // padding
    let mut padv = Vec::new();
    let mut v = 2 * a + 1;
    while padv.len() < pad {
        let r = v % q;
        let good = r != 0 && r != a && r != a + 1;
        let take = if ctrl == Ctrl::BadPad { r == a } else { good };
        if take { padv.push(v); }
        v += 1;
    }
    anchor.extend(padv);
    // distinctness
    let mut all: Vec<I> = anchor.iter().map(|b| b * l).collect(); all.extend(zs.iter()); all.extend(xs.iter());
    let n0 = all.len(); all.sort(); all.dedup();
    assert!(all.len() == n0, "speed collision");
    Inst { l, a, q, anchor, zs, xs, xinfo, pads: pad }
}
fn sat(nv: usize, clauses: &[Vec<(usize, bool)>]) -> bool {
    // convention: true <-> residue 2, false <-> residue 1; clause satisfied if some literal true
    for m in 0..(1u32 << nv) {
        if clauses.iter().all(|cl| cl.iter().any(|&(v, pos)| (((m >> v) & 1) == 1) == pos)) { return true; }
    }
    false
}
fn solutions_exist(primes: &[I], inst: &Inst) -> bool {
    let l = inst.l;
    // x solution iff p !| x, and x != rho mod Q for all pairs
    for x in 0..l {
        if primes.iter().any(|p| x % p == 0) { continue; }
        if inst.xinfo.iter().any(|&(rho, qq, _)| (x - rho).rem_euclid(qq) == 0) { continue; }
        return true;
    }
    false
}
fn eps_q2(q: I) -> F { F::new(1, q * q) }

fn clauses3() -> Vec<Vec<(usize, bool)>> {
    let mut v = Vec::new();
    for m in 0..8u32 { v.push(vec![(0, m & 1 == 1), (1, m & 2 == 2), (2, m & 4 == 4)]); }
    v
}
fn clauses2() -> Vec<Vec<(usize, bool)>> {
    let mut v = Vec::new();
    for m in 0..4u32 { v.push(vec![(0, m & 1 == 1), (1, m & 2 == 2)]); }
    v
}

struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn below(&mut self, n: u64) -> u64 { self.next() % n } }

// tiny family: primes 3,5, 2-literal clauses, a given; decide with D3, D2, D1
fn tiny_mode(a: I, ctrl: Ctrl) {
    let primes = [3, 5];
    let pool = clauses2();
    let (mut bad, mut cnt, mut nsat) = (0, 0, 0);
    for mask in 0..(1u32 << pool.len()) {
        let cls: Vec<_> = (0..pool.len()).filter(|i| mask >> i & 1 == 1).map(|i| pool[i].clone()).collect();
        let r = panic::catch_unwind(|| {
            let inst = build(&primes, &cls, a, ctrl, 0);
            let s = sat(2, &cls);
            let sol = solutions_exist(&primes, &inst);
            let full = inst.full();
            let lam = inst.lam();
            let ml = ml_brute(&full);
            let lo = lam.sub(eps_q2(inst.q));
            let d1l = d1(&full, lam); let d1lo = d1(&full, lo);
            let d2l = d2(inst.l, &inst.anchor, &inst.others(), lam); let d2lo = d2(inst.l, &inst.anchor, &inst.others(), lo);
            (s, sol, ml, lam, lo, d1l, d1lo, d2l, d2lo, inst.n())
        });
        match r {
            Ok((s, sol, ml, lam, lo, d1l, d1lo, d2l, d2lo, n)) => {
                cnt += 1; if s { nsat += 1; }
                let brute_yes = ml.eq(&lam) || lam.lt(&ml);
                let brute_lo = lo.le(&ml);
                let consistent = (s == sol) && (brute_yes == s) && (d1l == brute_yes) && (d2l == brute_yes) && (d1lo == brute_lo) && (d2lo == brute_lo) && (s || !brute_lo);
                let thr_ok = if s { ml.eq(&lam) } else { ml.lt(&lo) };
                if !consistent || !thr_ok { bad += 1; println!("MISMATCH mask={} sat={} sol={} ML={}/{} lam={}/{} d1={} {} d2={} {} n={}", mask, s, sol, ml.n, ml.d, lam.n, lam.d, d1l, d1lo, d2l, d2lo, n); }
                if !s { println!("  unsat mask={} ML={}/{} lam={}/{} lam-1/q^2={}/{} n={}", mask, ml.n, ml.d, lam.n, lam.d, lo.n, lo.d, n); }
            }
            Err(_) => { println!("OVERFLOW/panic mask={}", mask); }
        }
    }
    println!("tiny a={} ctrl={:?}: instances={} sat={} unsat={} NOT-matching-theorem={}", a, ctrl, cnt, nsat, cnt - nsat, bad);
}

// 3 variables, primes 3,5,7, a given: all 256 subsets with D2; yes => D2(lam) and not D2(lam+eps); no => not D2(lam-1/q^2)
fn three_mode(a: I, ctrl: Ctrl, pad: usize, full_d1: usize) {
    let primes = [3, 5, 7];
    let pool = clauses3();
    let (mut ok, mut bad, mut nsat, mut nunsat, mut d1done) = (0, 0, 0, 0, 0);
    let mut minn = usize::MAX; let mut maxn = 0;
    for mask in 0..256u32 {
        let cls: Vec<_> = (0..8).filter(|i| mask >> i & 1 == 1).map(|i| pool[i].clone()).collect();
        let r = panic::catch_unwind(|| {
            let inst = build(&primes, &cls, a, ctrl, pad);
            let s = sat(3, &cls);
            let sol = solutions_exist(&primes, &inst);
            let lam = inst.lam();
            let lo = lam.sub(eps_q2(inst.q));
            let hi = lam.add(F::new(1, 1000 * inst.q * inst.q));
            let o = inst.others();
            let y = d2(inst.l, &inst.anchor, &o, lam);
            let above = d2(inst.l, &inst.anchor, &o, hi);
            let nlo = d2(inst.l, &inst.anchor, &o, lo);
            let mut dd1 = None;
            if (mask as usize) % (256 / full_d1.max(1)).max(1) == 0 || mask == 255 {
                let full = inst.full();
                dd1 = Some((d1(&full, lam), d1(&full, lo)));
            }
            (s, sol, y, above, nlo, inst.n(), dd1, inst.xs.len() + inst.zs.len())
        });
        match r {
            Ok((s, sol, y, above, nlo, n, dd1, e)) => {
                if s { nsat += 1 } else { nunsat += 1 }
                minn = minn.min(n); maxn = maxn.max(n);
                let good = (s == sol) && (y == s) && !above && (if s { nlo } else { !nlo });
                let mut good2 = good;
                if let Some((a1, a2)) = dd1 { d1done += 1; if a1 != y || a2 != nlo { good2 = false; println!("D1/D2 DISAGREE mask={}", mask); } }
                if good2 { ok += 1 } else { bad += 1; if bad < 6 { println!("  mismatch mask={} sat={} sol={} yes={} above={} nlo={} E={} n={}", mask, s, sol, y, above, nlo, e, n); } }
            }
            Err(_) => println!("OVERFLOW/panic mask={}", mask),
        }
    }
    println!("three a={} ctrl={:?} pad={}: ok={} NOT-matching-theorem={} sat={} unsat={} n in [{},{}] D1-cross-checked={}", a, ctrl, pad, ok, bad, nsat, nunsat, minn, maxn, d1done);
}

// bisect actual ML in no instance over [lam/2, lam] with denominators q^2*4096
fn no_value_mode(a: I) {
    let primes = [3, 5, 7];
    let cls = clauses3();
    let inst = build(&primes, &cls, a, Ctrl::Good, 0);
    assert!(!sat(3, &cls));
    let q = inst.q; let den = q * q * 4096;
    let o = inst.others();
    let mut lo = den / q; // delta = lo/den = 1/q ... lam/2
    let mut hi = 2 * den / q; // lam
    assert!(d2(inst.l, &inst.anchor, &o, F::new(lo, den)));
    assert!(!d2(inst.l, &inst.anchor, &o, F::new(hi, den)));
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if d2(inst.l, &inst.anchor, &o, F::new(mid, den)) { lo = mid } else { hi = mid }
    }
    // ML in [lo/den, hi/den)
    let lam = inst.lam();
    let gap = lam.sub(F::new(lo, den)); // lam - ML <= this (ML >= lo/den)
    let gap2 = lam.sub(F::new(hi, den));
    println!("no-instance a={} q={} ML in [{}/{}, {}/{}); lam-ML in ({} / {}, {} / {}] ; (lam-ML)*q^2 in ({:.4}, {:.4}] (display only)", a, q, lo, den, hi, den, gap2.n, gap2.d, gap.n, gap.d, gap2.n as f64 / gap2.d as f64 * (q * q) as f64, gap.n as f64 / gap.d as f64 * (q * q) as f64);
}

// 4 variables random formulas, D2 only, anchor feasible sets cached per (pad)
fn four_mode(a: I, count: usize, seed: u64, pad_choices: &[usize], ctrl: Ctrl) {
    let primes = [3, 5, 7, 11];
    let mut rng = Rng(seed);
    let (mut ok, mut bad, mut ns, mut nu, mut over) = (0, 0, 0, 0, 0);
    let mut maxn = 0;
    let mut cache: std::collections::HashMap<usize, (Vec<Iv>, Vec<Iv>, Vec<Iv>)> = std::collections::HashMap::new();
    for it in 0..count {
        let m = 3 + rng.below(28) as usize;
        let mut cls = Vec::new();
        for _ in 0..m {
            let skip = rng.below(4) as usize;
            let vars: Vec<usize> = (0..4).filter(|&x| x != skip).collect();
            cls.push(vars.into_iter().map(|v| (v, rng.below(2) == 1)).collect::<Vec<_>>());
        }
        let pad = pad_choices[it % pad_choices.len()];
        let r = panic::catch_unwind(panic::AssertUnwindSafe(|| {
            let inst = build(&primes, &cls, a, ctrl, pad);
            let lam = inst.lam();
            let lo = lam.sub(eps_q2(inst.q));
            let hi = lam.add(F::new(1, 1000 * inst.q * inst.q));
            if !cache.contains_key(&pad) {
                cache.insert(pad, (feasible_anchor(&inst.anchor, lam), feasible_anchor(&inst.anchor, hi), feasible_anchor(&inst.anchor, lo)));
            }
            let (fl, fh, fo) = cache.get(&pad).unwrap();
            let s = sat(4, &cls);
            let sol = solutions_exist(&primes, &inst);
            let o = inst.others();
            let y = d2fa(fl, inst.l, &o, lam);
            let above = d2fa(fh, inst.l, &o, hi);
            let nlo = d2fa(fo, inst.l, &o, lo);
            (s, sol, y, above, nlo, inst.n())
        }));
        match r {
            Ok((s, sol, y, above, nlo, n)) => {
                if s { ns += 1 } else { nu += 1 }
                maxn = maxn.max(n);
                let good = (s == sol) && (y == s) && !above && (if s { nlo } else { !nlo });
                if good { ok += 1 } else { bad += 1 }
            }
            Err(_) => over += 1,
        }
    }
    println!("four a={} ctrl={:?} count={} sat={} unsat={} ok={} NOT-matching-theorem={} overflow={} max n={}", a, ctrl, count, ns, nu, ok, bad, over, maxn);
}

// explicit time check in sat instance: distances of each group at t = s/(qL)
fn time_mode(a: I) {
    let primes = [3, 5, 7];
    let pool = clauses3();
    // pick a satisfiable subset: clauses with mask 0b00000111 etc; try masks until sat with some solutions
    for mask in [0b0000_0111u32, 0b0101_0101, 0b1111_1110, 0b0011_1100] {
        let cls: Vec<_> = (0..8).filter(|i| mask >> i & 1 == 1).map(|i| pool[i].clone()).collect();
        let inst = build(&primes, &cls, a, Ctrl::Good, 7);
        let (l, q) = (inst.l, inst.q);
        let mut found = 0;
        for x in 0..l {
            if primes.iter().any(|p| x % p == 0) { continue; }
            if inst.xinfo.iter().any(|&(rho, qq, _)| (x - rho).rem_euclid(qq) == 0) { continue; }
            // s = 2 mod q, s = x mod L
            let mut s = 2;
            while (s - x).rem_euclid(l) != 0 { s += q; }
            let md = q * l; // t = s/md
            let dist = |w: I| -> F { let r = mul(s, w).rem_euclid(md); F::new(r.min(md - r), md) };
            let mut mn = F::int(1);
            let (mut ma, mut mz, mut mx) = (F::int(1), F::int(1), F::int(1));
            for b in &inst.anchor { let d = dist(b * l); ma = ma.min(d); }
            for w in &inst.zs { let d = dist(*w); mz = mz.min(d); }
            for w in &inst.xs { let d = dist(*w); mx = mx.min(d); }
            mn = mn.min(ma).min(mz).min(mx);
            println!("a={} mask={} x={} s={} min dist: anchor+pad={}/{} Z={}/{} X={}/{} overall={}/{} lambda={}/{} overall==lambda:{}", a, mask, x, s, ma.n, ma.d, mz.n, mz.d, mx.n, mx.d, mn.n, mn.d, inst.lam().n, inst.lam().d, mn.eq(&inst.lam()));
            found += 1; if found >= 2 { break; }
        }
    }
}

// validate deciders against brute force on random small sets
fn selftest(cnt: usize, seed: u64) {
    let mut rng = Rng(seed);
    let (mut bad1, mut bad2) = (0, 0);
    for _ in 0..cnt {
        let k = 1 + rng.below(5) as usize;
        let mut v: Vec<I> = Vec::new();
        while v.len() < k { let x = 1 + rng.below(40) as I; if !v.contains(&x) { v.push(x); } }
        let den = 2 + rng.below(40) as I;
        let num = 1 + rng.below((den / 2) as u64) as I;
        let delta = F::new(num, den);
        if delta.n * 2 > delta.d { continue; }
        let ml = ml_brute(&v);
        let want = delta.le(&ml);
        if d1(&v, delta) != want { bad1 += 1; }
        // D2 with L in {1,2,3,4,6}: use L as multiplier on a subset
        let l = [1, 2, 3, 4, 6][rng.below(5) as usize] as I;
        let mut anchor = Vec::new(); let mut others = Vec::new();
        let mut full = Vec::new();
        for &x in &v { if rng.below(2) == 0 { anchor.push(x); full.push(x * l); } else { others.push(x); full.push(x); } }
        let mut ff = full.clone(); ff.sort(); ff.dedup();
        if ff.len() != full.len() { continue; }
        let want2 = delta.le(&ml_brute(&full));
        if d2(l, &anchor, &others, delta) != want2 { bad2 += 1; }
    }
    println!("selftest cnt={} mismatches D1={} D2={}", cnt, bad1, bad2);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let p = |i: usize| -> I { args[i].parse().unwrap() };
    let ctrl = |s: &str| match s { "good" => Ctrl::Good, "nopin" => Ctrl::NoPin, "wrongc" => Ctrl::WrongC, "badpad" => Ctrl::BadPad, _ => panic!("ctrl") };
    match args[1].as_str() {
        "selftest" => selftest(p(2) as usize, p(3) as u64),
        "pin" => pin_mode(p(2), p(3), p(4)),
        "tiny" => tiny_mode(p(2), ctrl(&args[3])),
        "three" => three_mode(p(2), ctrl(&args[3]), p(4) as usize, p(5) as usize),
        "novalue" => no_value_mode(p(2)),
        "four" => { let pads: Vec<usize> = args[6].split(',').map(|x| x.parse().unwrap()).collect(); four_mode(p(2), p(3) as usize, p(4) as u64, &pads, ctrl(&args[5])) }
        "time" => time_mode(p(2)),
        _ => println!("modes"),
    }
}
