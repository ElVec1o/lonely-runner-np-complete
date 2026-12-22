// Own exact deciders and generator for the DP construction. i128 with checked arithmetic, no floats in decisions.
use std::cmp::Ordering;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering as AO};
type I = i128;

macro_rules! mulc { ($a:expr, $b:expr) => { ($a).checked_mul($b).expect("OVERFLOW mul") }; }
macro_rules! addc { ($a:expr, $b:expr) => { ($a).checked_add($b).expect("OVERFLOW add") }; }

fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn modinv(a: I, m: I) -> I {
    let (mut r0, mut r1, mut s0, mut s1) = (m, a.rem_euclid(m), 0 as I, 1 as I);
    while r1 != 0 { let q = r0 / r1; let t = r0 - q * r1; r0 = r1; r1 = t; let t = s0 - q * s1; s0 = s1; s1 = t; }
    assert!(r0 == 1, "modinv: not coprime");
    s0.rem_euclid(m)
}
fn crt(a1: I, m1: I, a2: I, m2: I) -> I {
    // x = a1 mod m1, x = a2 mod m2, coprime moduli, result in [0, m1 m2)
    let k = ((a2 - a1).rem_euclid(m2) * modinv(m1, m2)).rem_euclid(m2);
    a1.rem_euclid(m1) + m1 * k
}
fn is_prime(n: I) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }

// exact rationals
#[derive(Clone, Copy, Debug)]
struct R { n: I, d: I }
impl R {
    fn new(n: I, d: I) -> R { assert!(d != 0); let (n, d) = if d < 0 { (-n, -d) } else { (n, d) }; let g = gcd(n, d).max(1); R { n: n / g, d: d / g } }
    fn int(n: I) -> R { R { n, d: 1 } }
    fn add(self, o: R) -> R { R::new(addc!(mulc!(self.n, o.d), mulc!(o.n, self.d)), mulc!(self.d, o.d)) }
    fn sub(self, o: R) -> R { R::new(addc!(mulc!(self.n, o.d), -mulc!(o.n, self.d)), mulc!(self.d, o.d)) }
    fn mulint(self, k: I) -> R { R::new(mulc!(self.n, k), self.d) }
    fn divint(self, k: I) -> R { R::new(self.n, mulc!(self.d, k)) }
    fn cmp(&self, o: &R) -> Ordering { mulc!(self.n, o.d).cmp(&mulc!(o.n, self.d)) }
    fn floor(&self) -> I { self.n.div_euclid(self.d) }
    fn ceil(&self) -> I { -((-self.n).div_euclid(self.d)) }
    fn le(&self, o: &R) -> bool { self.cmp(o) != Ordering::Greater }
    fn max(self, o: R) -> R { if self.cmp(&o) == Ordering::Less { o } else { self } }
    fn min(self, o: R) -> R { if self.cmp(&o) == Ordering::Greater { o } else { self } }
}

// ---------- instance generator ----------
#[derive(Clone)]
struct Inst { m: I, pi: I, vars: Vec<I>, x: Vec<(I, I)>, pin: bool, cpl: bool, wp: bool, wm: bool }
struct Phi { vars: Vec<I>, clauses: Vec<Vec<(I, I)>> } // clause: list of (prime, falsifying residue 1 or 2)

fn clause_pair(cl: &Vec<(I, I)>, pi: I, coupled: bool) -> Option<(I, I)> {
    let (mut r, mut q) = if coupled { (1, pi) } else { (0, 1) };
    for &(p, res) in cl { r = crt(r, q, res, p); q *= p; }
    if q == 1 { None } else { Some((r, q)) }
}
fn build_inst(m: I, pi: I, p1: &Phi, p2: &Phi, coupled2: bool) -> Inst {
    let mut vars = vec![]; let mut x = vec![];
    for p in p1.vars.iter().chain(p2.vars.iter()) { vars.push(*p); for r in 3..*p { x.push((r, *p)); } }
    for r in 2..pi { x.push((r, pi)); }
    for cl in &p1.clauses { x.push(clause_pair(cl, pi, false).unwrap()); }
    for cl in &p2.clauses { if let Some(t) = clause_pair(cl, pi, coupled2) { x.push(t); } }
    Inst { m, pi, vars, x, pin: true, cpl: true, wp: true, wm: true }
}
fn build_v(ins: &Inst) -> (Vec<I>, I) {
    let m = ins.m; let h = m + 1; let p0 = 2 * m + 1; let pi = ins.pi;
    assert!(is_prime(p0) && m >= 4 && is_prime(pi) && 2 * pi <= m);
    let mut l = h * p0 * pi; for p in &ins.vars { l *= p; }
    for p in ins.vars.iter().chain([pi].iter()) { assert!(is_prime(*p) && gcd(*p, h * m * p0) == 1, "bad prime {}", p); }
    let mut v: Vec<I> = vec![];
    for j in 1..m { v.push(j * l); }
    let mut b = 2; while 2 * b < h { if gcd(b, h) == 1 { v.push(b * m * (l / h)); } b += 1; }
    for ell in 2..h { if is_prime(ell) && h % ell == 0 { v.push(m * (l / ell)); } }
    for p in &ins.vars { v.push(m * (l / p)); }
    for &(r, q) in &ins.x {
        assert!(q >= 2 && q <= m - 1 && gcd(r, q) == 1, "clause modulus {} needs M>={} (r={})", q, q + 1, r);
        let rinv = modinv(r, q);
        let mut c = 0; let mut found = false;
        for k in 0..q { c = 1 + h * k; if c % q == rinv % q { found = true; break; } }
        assert!(found); assert!(c >= 1 && c < h * q);
        v.push(c * m * (l / (h * q)));
    }
    if ins.pin { for b in 3..=m { v.push(b * m * (l / p0)); } }
    if ins.cpl {
        let mut c = 0; for k in 0..p0 { c = 1 + h * k; if c % p0 == p0 - 1 { break; } }
        assert!(c % p0 == p0 - 1 && c < h * p0);
        v.push(c * m * (l / (h * p0)));
    }
    let ms = h * p0 * pi;
    let mut cs = 0; let mut ok = false;
    for k in 0..(p0 * pi) { let c = pi + h * k; if c % p0 == (2 * pi) % p0 && c % pi == 1 { cs = c; ok = true; break; } }
    assert!(ok && cs >= 1 && cs < ms);
    if ins.wp { v.push(cs * m * (l / ms)); }
    if ins.wm { v.push((ms - cs) * m * (l / ms)); }
    v.sort(); v.dedup(); assert!(v[0] > 0);
    (v, l)
}

// ---------- decider G: generic candidate enumeration (paper Sec. np idea, own code) ----------
// nonempty(F_delta), delta = p/q < 1/2. Least element of F is (s+delta)/v.
fn g_nonempty(v: &Vec<I>, p: I, q: I, threads: usize) -> bool {
    let found = AtomicBool::new(false);
    let mut tasks: Vec<(usize, I, I)> = vec![]; // (index of v, s0, s1)
    for (i, &vv) in v.iter().enumerate() { let chunk = 1 << 20; let mut s = 0; while s < vv { tasks.push((i, s, (s + chunk).min(vv))); s += chunk; } }
    let next = AtomicU64::new(0);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                if found.load(AO::Relaxed) { return; }
                let ti = next.fetch_add(1, AO::Relaxed) as usize; if ti >= tasks.len() { return; }
                let (i, s0, s1) = tasks[ti]; let vv = v[i]; let den = mulc!(q, vv); let lo = mulc!(p, vv); let hi = mulc!(q - p, vv);
                for s in s0..s1 {
                    let num = addc!(mulc!(s, q), p);
                    let mut ok = true;
                    for &w in v.iter() { let r = mulc!(num, w) % den; if r < lo || r > hi { ok = false; break; } }
                    if ok { found.store(true, AO::Relaxed); return; }
                }
            });
        }
    });
    found.load(AO::Relaxed)
}
// returns (ML>=delta, ML>delta) using ML in {j/(v1+v2)} U {1/2}: ML>delta iff ML>=delta+1/(2 q maxV)
fn g_class(v: &Vec<I>, p: I, q: I, threads: usize) -> (bool, bool) {
    let ge = g_nonempty(v, p, q, threads);
    if !ge { return (false, false); }
    let mx = *v.iter().max().unwrap();
    let (p2, q2) = (addc!(mulc!(2 * p, mx), 1), mulc!(2 * q, mx));
    if 2 * p2 >= q2 { return (true, false); }
    (true, g_nonempty(v, p2, q2, threads))
}

// ---------- decider S: structured, uses the dilated clock {jL: j<=K} in V (own derivation) ----------
fn intersect_lists(a: &Vec<(R, R)>, b: &Vec<(R, R)>) -> Vec<(R, R)> {
    let mut out = vec![];
    for x in a { for y in b { let lo = x.0.max(y.0); let hi = x.1.min(y.1); if lo.le(&hi) { out.push((lo, hi)); } } }
    out
}
fn sv_inter(lo: R, hi: R, v: I, p: I, q: I, out: &mut Vec<(R, R)>) {
    let ua = lo.mulint(v); let ub = hi.mulint(v); let dl = R::new(p, q);
    let smin = ua.sub(R::new(q - p, q)).ceil(); let smax = ub.sub(dl).floor();
    let mut s = smin;
    while s <= smax {
        let l2 = ua.max(R::int(s).add(dl)); let h2 = ub.min(R::int(s + 1).sub(dl));
        if l2.le(&h2) { out.push((l2.divint(v), h2.divint(v))); }
        s += 1;
    }
}
fn s_class(v: &Vec<I>, l: I, kk: I, p: I, q: I, threads: usize) -> (bool, bool, u64, u64) {
    for j in 1..=kk { assert!(v.contains(&(j * l)), "clock missing"); }
    let rest: Vec<I> = v.iter().cloned().filter(|w| !(w % l == 0 && w / l <= kk)).collect();
    let mut y = vec![(R::int(0), R::int(1))];
    for j in 1..=kk {
        let mut sj = vec![];
        for s in 0..j { sj.push((R::new(s * q + p, q * j), R::new((s + 1) * q - p, q * j))); }
        y = intersect_lists(&y, &sj);
    }
    let pieces = AtomicU64::new(0); let pos = AtomicU64::new(0);
    std::thread::scope(|sc| {
        for th in 0..threads {
            let (y, rest, pieces, pos) = (&y, &rest, &pieces, &pos);
            sc.spawn(move || {
                let mut k = th as I;
                while k < l {
                    for &(a, b) in y.iter() {
                        let ta = a.add(R::int(k)).divint(l); let tb = b.add(R::int(k)).divint(l);
                        let mut cur = vec![(ta, tb)];
                        for &w in rest.iter() {
                            let mut nxt = vec![];
                            for &(lo, hi) in cur.iter() { sv_inter(lo, hi, w, p, q, &mut nxt); }
                            cur = nxt; if cur.is_empty() { break; }
                        }
                        for (lo, hi) in cur { pieces.fetch_add(1, AO::Relaxed); if lo.cmp(&hi) == Ordering::Less { pos.fetch_add(1, AO::Relaxed); } }
                    }
                    k += threads as I;
                }
            });
        }
    });
    let (pc, ps) = (pieces.load(AO::Relaxed), pos.load(AO::Relaxed));
    (pc > 0, ps > 0, pc, ps)
}

// ---------- tests ----------
fn name_class(ge_b: bool, gt_b: bool, ge_m: bool) -> &'static str {
    if ge_m { "ML=1/M" } else if gt_b { "beta<ML<1/M" } else if ge_b { "ML=beta" } else { "ML<beta" }
}
struct Res { cls: &'static str, line: String }
fn run_s(ins: &Inst, threads: usize) -> Res {
    let (v, l) = build_v(ins); let m = ins.m; let h = m + 1; let p0 = 2 * m + 1;
    let (bp, bq) = (2 * m + 3, h * p0);
    let (ge_m, _, pm, _) = s_class(&v, l, m - 1, 1, m, threads);
    let (ge_b, gt_b, pb, ps) = s_class(&v, l, m - 1, bp, bq, threads);
    let cls = name_class(ge_b, gt_b, ge_m);
    Res { cls, line: format!("n={} maxV={} L={} | F(1/M): {} pieces; F(beta): {} pieces, {} of positive length -> {}", v.len(), v.iter().max().unwrap(), l, pm, pb, ps, cls) }
}
fn run_g(ins: &Inst, threads: usize) -> Res {
    let (v, _l) = build_v(ins); let m = ins.m; let h = m + 1; let p0 = 2 * m + 1;
    let (ge_m, _) = g_class(&v, 1, m, threads);
    let (ge_b, gt_b) = g_class(&v, 2 * m + 3, h * p0, threads);
    let cls = name_class(ge_b, gt_b, ge_m);
    Res { cls, line: format!("G: {}", cls) }
}

fn lcg(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 33 }

fn selftest(threads: usize) {
    // classical: ML({1..n}) = 1/(n+1) for n<=6
    for n in 1..=7i128 {
        let v: Vec<I> = (1..=n).collect();
        let (a, b) = g_class(&v, 1, n + 1, threads); let (c, d) = g_class(&v, 1, n + 2, threads);
        println!("selftest [1..{}]: ML>=1/{}:{} ML>1/{}:{} ; ML>=1/{}:{} (expect true,false,true)", n, n + 1, a, n + 1, b, n + 2, c);
        let _ = d;
    }
    // random sets with a dilated clock: compare G and S at several deltas
    let mut seed = 12345u64; let mut agree = 0; let mut total = 0; let mut disagree = 0;
    for _ in 0..60 {
        let kk = 3 + (lcg(&mut seed) % 4) as I; let l = 3 + (lcg(&mut seed) % 6) as I; let m = kk + 1;
        let mut v: Vec<I> = (1..=kk).map(|j| j * l).collect();
        for _ in 0..(1 + lcg(&mut seed) % 4) { v.push(1 + (lcg(&mut seed) % (m * l * 2) as u64) as I); }
        v.sort(); v.dedup();
        for &(p, q) in &[(1 as I, m), (2 * m - 1, 2 * m * m), (m - 1, m * m), (1, m + 1)] {
            if 2 * p >= q { continue; }
            let gg = g_class(&v, p, q, 1);
            let ss = s_class(&v, l, kk, p, q, 1);
            total += 1; if gg == (ss.0, ss.1) { agree += 1; } else { disagree += 1; println!("DISAGREE v={:?} delta={}/{} G={:?} S={:?}", v, p, q, gg, (ss.0, ss.1)); }
        }
    }
    println!("selftest random clock sets: {} comparisons, {} agree, {} disagree", total, agree, disagree);
}

fn phi_none() -> Phi { Phi { vars: vec![], clauses: vec![] } }
fn small_case(m: I, p1sat: bool, p2sat: bool) -> Inst {
    let p1 = Phi { vars: vec![7], clauses: if p1sat { vec![vec![(7, 1)]] } else { vec![vec![(7, 1)], vec![(7, 2)]] } };
    let p2 = Phi { vars: vec![], clauses: if p2sat { vec![] } else { vec![vec![]] } };
    build_inst(m, 5, &p1, &p2, true)
}
fn coupled_case(m: I, p1sat: bool, p2sat: bool, coupled: bool) -> Inst {
    let p1 = Phi { vars: vec![11], clauses: if p1sat { vec![vec![(11, 1)]] } else { vec![vec![(11, 1)], vec![(11, 2)]] } };
    let p2 = Phi { vars: vec![7], clauses: if p2sat { vec![vec![(7, 1)]] } else { vec![vec![(7, 1)], vec![(7, 2)]] } };
    build_inst(m, 5, &p1, &p2, coupled)
}
fn expect(p1sat: bool, p2sat: bool) -> &'static str { if !p1sat { "ML<beta" } else if p2sat { "ML=1/M" } else { "ML=beta" } }

fn suite(m: I, coupled: bool, with_g: bool, controls: bool, threads: usize) {
    let _ = phi_none();
    let mut bad = 0;
    for &(a, b) in &[(true, true), (true, false), (false, true), (false, false)] {
        let ins = if coupled { coupled_case(m, a, b, true) } else { small_case(m, a, b) };
        let r = run_s(&ins, threads);
        let mut line = format!("M={} {} P1sat={} P2sat={} expect {} : S {} {}", m, if coupled { "coupled-clause" } else { "empty-clause" }, a, b, expect(a, b), if r.cls == expect(a, b) { "OK" } else { bad += 1; "MISMATCH" }, r.line);
        if with_g { let g = run_g(&ins, threads); line += &format!(" | {} {}", g.line, if g.cls == r.cls { "agree" } else { bad += 1; "G-S-DISAGREE" }); }
        println!("{}", line);
    }
    if controls {
        let base = |c: &dyn Fn(&mut Inst)| { let mut i = if coupled { coupled_case(m, true, false, true) } else { small_case(m, true, false) }; c(&mut i); i };
        let list: Vec<(&str, Inst)> = vec![
            ("no w+-", base(&|i| { i.wp = false; i.wm = false; })),
            ("w+ only", base(&|i| { i.wm = false; })),
            ("w- only", base(&|i| { i.wp = false; })),
            ("no coupling speed", base(&|i| { i.cpl = false; })),
            ("no pinning speeds", base(&|i| { i.pin = false; })),
        ];
        for (nm, ins) in list { let r = run_s(&ins, threads); println!("M={} CONTROL middle case, {} : {} {}", m, nm, if r.cls != "ML=beta" { "deviates (good)" } else { bad += 1; "STILL ML=beta (control fails to fail)" }, r.line); }
        if coupled { let ins = coupled_case(m, true, false, false); let r = run_s(&ins, threads); println!("M={} CONTROL middle case, Phi2 clauses uncoupled from pi: {} {}", m, if r.cls == "ML<beta" { "ML<beta as predicted" } else { bad += 1; "UNEXPECTED" }, r.line); }
    }
    println!("M={} suite done, problems={}", m, bad);
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let threads = 3;
    match a[1].as_str() {
        "selftest" => selftest(threads),
        "small" => { let m: I = a[2].parse().unwrap(); suite(m, false, a[3] == "g", true, threads) }
        "coupled" => { let m: I = a[2].parse().unwrap(); suite(m, true, false, a[3] == "c", threads) }
        _ => panic!("mode"),
    }
}
