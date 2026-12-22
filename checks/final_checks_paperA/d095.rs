// Own exact checks for Paper A. u128 integers, every multiplication/addition checked (panic = overflow = "not run").
use std::cmp::Ordering;
use std::cmp::Ordering::*;
use std::env;
type U = u128;
fn gcd(a: U, b: U) -> U { if b == 0 { a } else { gcd(b, a % b) } }
fn mul(a: U, b: U) -> U { a.checked_mul(b).expect("OVF") }
fn add(a: U, b: U) -> U { a.checked_add(b).expect("OVF") }
fn pw(b: U, e: u32) -> U { let mut r = 1; for _ in 0..e { r = mul(r, b); } r }
fn fact(n: U) -> U { let mut r = 1; for i in 2..=n { r = mul(r, i); } r }
fn cdiv(a: U, b: U) -> U { (a + b - 1) / b } // small values only
fn cdiv_c(a: U, b: U) -> U { let q = a / b; if q * b == a { q } else { q + 1 } }

#[derive(Clone, Copy, Debug)]
struct Fr { n: U, d: U }
fn cmpf(a: Fr, b: Fr) -> Ordering { mul(a.n, b.d).cmp(&mul(b.n, a.d)) }
fn fr(n: U, d: U) -> Fr { let g = gcd(n, d); if g > 1 { Fr { n: n / g, d: d / g } } else { Fr { n, d } } }

// ---------- rng ----------
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn range(&mut self, lo: u64, hi: u64) -> u64 { lo + self.next() % (hi - lo + 1) }
}

// ---------- depth-first exact decider: exists t in [0,1/2] with ||t v|| >= delta (closed) or > delta (strict) ----------
fn dfs(vs: &[U], idx: usize, lo: Fr, hi: Fr, dn: U, dd: U, strict: bool, nodes: &mut u64, cap: u64) -> Result<bool, ()> {
    *nodes += 1;
    if *nodes > cap { return Err(()); }
    if idx == vs.len() { return Ok(true); }
    let v = vs[idx];
    let s0 = mul(lo.n, v) / lo.d;
    let mut s = if s0 > 0 { s0 - 1 } else { 0 };
    let ld = mul(v, dd);
    loop {
        let left = Fr { n: add(mul(s, dd), dn), d: ld };
        let c = cmpf(left, hi);
        if c == Greater || (strict && c == Equal) { break; }
        let right = Fr { n: mul(s + 1, dd) - dn, d: ld };
        let nl = if cmpf(left, lo) == Less { lo } else { left };
        let nr = if cmpf(right, hi) == Greater { hi } else { right };
        let c2 = cmpf(nl, nr);
        let ok = if strict { c2 == Less } else { c2 != Greater };
        if ok { if dfs(vs, idx + 1, nl, nr, dn, dd, strict, nodes, cap)? { return Ok(true); } }
        s += 1;
    }
    Ok(false)
}
// returns Ok(Some(bool)) decided, Ok(None) cap hit
fn decide(v: &Vec<U>, dn: U, dd: U, strict: bool, cap: u64) -> Option<bool> {
    let mut vs = v.clone(); vs.sort(); vs.dedup();
    let mut nodes = 0u64;
    match dfs(&vs, 0, Fr { n: 0, d: 1 }, Fr { n: 1, d: 2 }, dn, dd, strict, &mut nodes, cap) { Ok(b) => Some(b), Err(_) => None }
}

// ---------- interval-list set machinery (closed intervals in [0,1]) ----------
type Set = Vec<(Fr, Fr)>;
fn set_intersect_speed(set: &Set, v: U, dn: U, dd: U) -> Set {
    let mut out: Set = Vec::new();
    let ld = mul(v, dd);
    for &(lo, hi) in set.iter() {
        let s0 = mul(lo.n, v) / lo.d;
        let mut s = if s0 > 0 { s0 - 1 } else { 0 };
        loop {
            let left = Fr { n: add(mul(s, dd), dn), d: ld };
            if cmpf(left, hi) == Greater { break; }
            let right = Fr { n: mul(s + 1, dd) - dn, d: ld };
            let nl = if cmpf(left, lo) == Less { lo } else { left };
            let nr = if cmpf(right, hi) == Greater { hi } else { right };
            if cmpf(nl, nr) != Greater {
                let (nl, nr) = (fr(nl.n, nl.d), fr(nr.n, nr.d));
                if let Some(last) = out.last_mut() { if cmpf(nl, last.1) != Greater { if cmpf(nr, last.1) == Greater { last.1 = nr; } s += 1; continue; } }
                out.push((nl, nr));
            }
            s += 1;
        }
    }
    out
}
fn set_f(speeds: &Vec<U>, dn: U, dd: U) -> Set {
    let mut set: Set = vec![(Fr { n: 0, d: 1 }, Fr { n: 1, d: 1 })];
    let mut vs = speeds.clone(); vs.sort(); vs.dedup();
    for v in vs { set = set_intersect_speed(&set, v, dn, dd); if set.is_empty() { break; } }
    set
}

// ---------- the reduction of Section 4 ----------
fn ilog_floor(g: U, y: U) -> u32 { let mut k = 0; let mut p = 1u128; while mul(p, g) <= y { p = mul(p, g); k += 1; } k }
fn ilog_ceil(g: U, y: U) -> u32 { let mut k = 0; let mut p = 1u128; while p < y { p = mul(p, g); k += 1; } k }
struct Depths { ki: Vec<u32>, ku: u32, k0: u32 }
// closed forms exactly as in eq. (depths)
fn depths_closed(kk: U, p: U, q: U, t: U, mi: &Vec<U>) -> Depths {
    let m = kk + 1; let g = kk + 2;
    let ki = mi.iter().map(|&x| ilog_floor(g, mul(p, mul(m, x)) / q)).collect();
    let yu = cdiv_c(mul(mul(2 * m, t), p), q);
    let ku = ilog_ceil(g, yu);
    let mmax = *mi.last().unwrap();
    let y0 = mul(mul(mul(p, p), mul(kk, pw(m, 3))), mmax) / q;
    let k0 = ilog_ceil(g, y0 + 1);
    Depths { ki, ku, k0 }
}
// definitions by minimality, cross-multiplied, own loops
fn depths_def(kk: U, p: U, q: U, t: U, mi: &Vec<U>) -> Depths {
    let m = kk + 1; let g = kk + 2;
    let mut ki = Vec::new();
    for &x in mi.iter() {
        // the unique k>=0 with 1 <= eta(k) M m_i < g  <=>  q g^k <= p M m_i < q g^(k+1)
        let mut found = None;
        let mut gk = 1u128; let mut k = 0u32;
        loop {
            let lhs = mul(q, gk); let rhs = mul(p, mul(m, x)); let up = mul(q, mul(gk, g));
            if lhs <= rhs && rhs < up { found = Some(k); break; }
            if lhs > rhs { break; }
            gk = mul(gk, g); k += 1;
        }
        ki.push(found.expect("no k_i"));
    }
    // k_u least k>=0 with eta(k) <= 1/(2 M T)  <=> 2 M T p <= q g^k
    let mut k = 0u32; let mut gk = 1u128;
    while !(mul(mul(2 * m, t), p) <= mul(q, gk)) { gk = mul(gk, g); k += 1; }
    let ku = k;
    let mmax = *mi.last().unwrap();
    let lhs = mul(mul(mul(p, p), mul(kk, pw(m, 3))), mmax);
    let mut k = 0u32; let mut gk = 1u128;
    while !(lhs < mul(q, gk)) { gk = mul(gk, g); k += 1; }
    Depths { ki, ku, k0: k }
}
#[derive(Clone)]
struct Inst { v: Vec<U>, dn: U, dd: U, m: usize }
fn block(c: U, k: u32, kk: U, g: U, out: &mut Vec<U>) {
    for j in 1..=kk { let mut x = mul(c, j); out.push(x); for _ in 0..k { x = mul(x, g); out.push(x); } }
}
// opt: 0 normal, 1 drop sum chain
fn build(kk: U, p: U, q: U, a: &Vec<U>, t_mode: u8, opt: u8) -> (Inst, Depths) {
    let m = a.len() as U; let mm = kk + 1; let g = kk + 2;
    let asum: U = a.iter().sum();
    let t = if t_mode == 0 { asum + q } else { mul(q, asum + 1) };
    let kappa = mul(mul(2 * kk, mul(kk + 2, kk + 1)), fact(m));
    let mut mi = Vec::new(); let mut ni = Vec::new();
    for i in 1..=m { let n = mul(kappa, i); ni.push(n); mi.push(add(mul(t, n), 1)); }
    let mut l = 1u128; for &x in mi.iter() { l = mul(l, x); }
    let ci: Vec<U> = mi.iter().map(|&x| mul(mm, l) / x).collect();
    let mut u = l; for i in 0..a.len() { u = add(u, mul(mul(a[i], ni[i]), ci[i])); }
    let d = depths_closed(kk, p, q, t, &mi);
    let d2 = depths_def(kk, p, q, t, &mi);
    assert!(d.ki == d2.ki && d.ku == d2.ku && d.k0 == d2.k0, "DEPTH MISMATCH");
    assert!(d.ki.iter().all(|&x| x >= 1) && d.ku >= 1 && d.k0 >= 1);
    let mut v = Vec::new();
    block(l, d.k0, kk, g, &mut v);
    for i in 0..a.len() { block(ci[i], d.ki[i], kk, g, &mut v); }
    if opt == 0 { block(u, d.ku, kk, g, &mut v); }
    let dn = q - mul(p, mm); let dd = mul(mm, q); // delta = 1/M - p/q
    (Inst { v, dn, dd, m: a.len() }, d)
}
fn partition_yes(a: &Vec<U>) -> bool {
    let n = a.len(); let s: U = a.iter().sum();
    for mask in 0u32..(1 << n) { let mut x = 0u128; for i in 0..n { if mask >> i & 1 == 1 { x += a[i]; } } if 2 * x == s { return true; } }
    false
}

// ---------- gap reduction (Section 6) with small kappa override ----------
fn build_gap(kk: U, p: U, q: U, p2: U, q2: U, a: &Vec<U>, kappa: U) -> (Inst, Inst, String) {
    let m = a.len() as U; let mm = kk + 1; let g = kk + 2;
    let asum: U = a.iter().sum(); let t = asum + q;
    // lambda = (p2/q2)/(p/q) = p2 q /(q2 p);  D = g q2 p - p2 q
    let dd_ = mul(g, mul(q2, p)) - mul(p2, q); // >0 iff lambda<g
    // R(k) >= R0  <=> g^k D >= 2 m p2 p M T kappa
    let rhs = mul(mul(mul(2 * m, p2), mul(p, mm)), mul(t, kappa));
    let mut k = 1u32; let mut gk = g;
    while !(mul(gk, dd_) >= rhs) { gk = mul(gk, g); k += 1; }
    let kstar = k;
    // R = g^k q/(p M T kappa); ceil
    let rr = cdiv_c(mul(gk, q), mul(mul(p, mm), mul(t, kappa)));
    let mut mi = Vec::new(); let mut si = Vec::new();
    for i in 0..m { let s = rr + i; si.push(s); mi.push(add(mul(mul(t, kappa), s), 1)); }
    let mut l = 1u128; for &x in mi.iter() { l = mul(l, x); }
    let ci: Vec<U> = mi.iter().map(|&x| mul(mm, l) / x).collect();
    let mut u = l; for i in 0..a.len() { u = add(u, mul(mul(mul(a[i], kappa), si[i]), ci[i])); }
    // k_u: g^k >= ceil(2 M T p2 / q2)
    let yu = cdiv_c(mul(2 * mm, mul(t, p2)), q2); let ku = ilog_ceil(g, yu).max(1);
    // k_0: least k with g^k >= floor(max(6M(M+1)T p2/q2, 4 K M^2 p2 p / D)) + 1
    let f1 = mul(6 * mm * (mm + 1), mul(t, p2)) / q2;
    let f2 = mul(mul(4 * kk, mm * mm), mul(p2, p)) / dd_;
    let k0 = ilog_ceil(g, f1.max(f2) + 1).max(1);
    let mut v = Vec::new();
    block(l, k0, kk, g, &mut v);
    for i in 0..a.len() { block(ci[i], kstar, kk, g, &mut v); }
    block(u, ku, kk, g, &mut v);
    let (dn, ddv) = (q - mul(p, mm), mul(mm, q));
    let (dn2, dd2) = (q2 - mul(p2, mm), mul(mm, q2));
    // approximate fact check (f64) G2, G3
    let lam = (p2 as f64 / q2 as f64) / (p as f64 / q as f64);
    let eps = p as f64 / q as f64; let gf = g as f64; let mf = mm as f64;
    let eta = |k: u32| eps / gf.powi(k as i32);
    let mut g2 = 0.0f64; let mut g2lo = f64::MAX;
    for i in 0..a.len() { let x = eta(kstar) * mf * mi[i] as f64; g2lo = g2lo.min(x); g2 = g2.max(lam * x + kk as f64 * mf * mf * lam * eta(k0)); }
    let mut e1 = 0.0; let mut sb = 0.0;
    for i in 0..a.len() { e1 += a[i] as f64 / (mf * t as f64 * mi[i] as f64); sb += (a[i] as f64 * kappa as f64 * si[i] as f64) / mi[i] as f64; }
    let e0 = lam * eta(k0) * (1.0 + mf * sb);
    let g3a = kk as f64 * e1 / eta(ku); let g3b = (lam * eta(ku) + e1 + e0) * mf * t as f64;
    let info = format!("kstar={} ku={} k0={} s={:?} |V|={} maxV={} G2lo={:.3} G2hi={:.3}(<{}) G3a={:.3}(<=1) G3b={:.3}(<1)", kstar, ku, k0, si, v.len(), v.iter().max().unwrap(), g2lo, g2, g, g3a, g3b);
    (Inst { v: v.clone(), dn, dd: ddv, m: a.len() }, Inst { v, dn: dn2, dd: dd2, m: a.len() }, info)
}

fn run_catch<F: FnOnce() -> R + std::panic::UnwindSafe, R>(f: F) -> Option<R> { std::panic::catch_unwind(f).ok() }

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let args: Vec<String> = env::args().collect();
    let mode_s: String = args.get(1).cloned().unwrap_or_default();
    let seed: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(95);
    let mut rng = Rng(0x9E3779B97F4A7C15 ^ seed.wrapping_mul(0xD1B54A32D192ED03));
    let h = std::thread::Builder::new().stack_size(256 << 20).spawn(move || {
    match mode_s.as_str() {
        "depths" => {
            // closed forms vs least-k definitions
            let n: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(5000);
            let (mut done, mut ovf, mut mism, mut yu_pow, mut y0_pow, mut y0p1_pow) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
            for it in 0..n {
                let kk = rng.range(1, 12) as U; let mm = kk + 1; let g = kk + 2;
                // epsilon = p0/q0 in (0, 2/(M(M+2)))
                let q0 = rng.range(2, 4000) as U; let maxp = (2 * q0 - 1) / (mm * (mm + 2)); // p0 M(M+2) < 2 q0
                if maxp == 0 { continue; }
                let p0 = rng.range(1, maxp as u64) as U; let gg = gcd(p0, q0); let (p, q) = (p0 / gg, q0 / gg);
                assert!(mul(mul(p, mm), mm + 2) < 2 * q);
                let m = rng.range(1, 4) as usize;
                let a: Vec<U> = (0..m).map(|_| rng.range(1, 40) as U).collect();
                let tm = (it % 2) as u8;
                let r = run_catch(|| {
                    let asum: U = a.iter().sum();
                    let t = if tm == 0 { asum + q } else { mul(q, asum + 1) };
                    let kappa = mul(mul(2 * kk, mul(kk + 2, kk + 1)), fact(m as U));
                    let mi: Vec<U> = (1..=m as U).map(|i| add(mul(t, mul(kappa, i)), 1)).collect();
                    let d = depths_closed(kk, p, q, t, &mi); let d2 = depths_def(kk, p, q, t, &mi);
                    let ok = d.ki == d2.ki && d.ku == d2.ku && d.k0 == d2.k0;
                    // boundary classes
                    let yu = cdiv_c(mul(mul(2 * mm, t), p), q);
                    let mut gp = 1u128; let mut isp = false; loop { if gp == yu { isp = true; } if gp >= yu { break; } gp = mul(gp, g); }
                    let mmax = *mi.last().unwrap();
                    let y0 = mul(mul(mul(p, p), mul(kk, pw(mm, 3))), mmax) / q;
                    let pw_ = |y: U| { let mut gp = 1u128; loop { if gp == y { return true; } if gp > y { return false; } gp = mul(gp, g); } };
                    (ok, isp, pw_(y0), pw_(y0 + 1))
                });
                match r { None => ovf += 1, Some((ok, a1, a2, a3)) => { done += 1; if !ok { mism += 1; } if a1 { yu_pow += 1; } if a2 { y0_pow += 1; } if a3 { y0p1_pow += 1; } } }
            }
            // targeted: Y_u exact power of g: p=1, q = 2 M s, T = s g^j (j>=2), so 2 M T p/q = g^j
            let mut tdone = 0u64; let mut tmism = 0u64; let mut tpow = 0u64;
            for _ in 0..(n / 5) {
                let kk = rng.range(1, 10) as U; let mm = kk + 1; let g = kk + 2;
                let j = rng.range(2, 6) as u32; let s = rng.range(1, 6) as U;
                let q = 2 * mm * s; let p = 1u128; // epsilon = 1/q must be < 2/(M(M+2)): need q > M(M+2)/2
                if !(mul(mul(p, mm), mm + 2) < 2 * q) { continue; }
                let t = mul(s, pw(g, j));
                let m = rng.range(1, 3) as usize;
                let r = run_catch(|| {
                    let kappa = mul(mul(2 * kk, mul(kk + 2, kk + 1)), fact(m as U));
                    let mi: Vec<U> = (1..=m as U).map(|i| add(mul(t, mul(kappa, i)), 1)).collect();
                    let d = depths_closed(kk, p, q, t, &mi); let d2 = depths_def(kk, p, q, t, &mi);
                    let yu = cdiv_c(mul(mul(2 * mm, t), p), q);
                    (d.ki == d2.ki && d.ku == d2.ku && d.k0 == d2.k0, yu == pw(g, j), d.ku, j)
                });
                if let Some((ok, ispow, ku, jj)) = r { tdone += 1; if !ok { tmism += 1; } if ispow { tpow += 1; assert_eq!(ku, jj); } }
            }
            println!("depths: random sets done={} overflow-skipped={} mismatches={} | boundary hits: Yu exact power {} , Y0 exact power {}, Y0+1 exact power {}", done, ovf, mism, yu_pow, y0_pow, y0p1_pow);
            println!("depths targeted (Y_u = g^j exactly, k_u must equal j): done={} mismatches={} exact-power cases={}", tdone, tmism, tpow);
            // controls: wrong rounding must differ
            let (mut c1, mut c2, mut c3, mut cn) = (0u64, 0u64, 0u64, 0u64);
            for _ in 0..3000 {
                let kk = rng.range(1, 8) as U; let mm = kk + 1; let g = kk + 2;
                let q0 = rng.range(2, 2000) as U; let maxp = (2 * q0 - 1) / (mm * (mm + 2)); if maxp == 0 { continue; }
                let p0 = rng.range(1, maxp as u64) as U; let gg = gcd(p0, q0); let (p, q) = (p0 / gg, q0 / gg);
                let a: Vec<U> = vec![rng.range(1, 30) as U, rng.range(1, 30) as U];
                let r = run_catch(|| {
                    let asum: U = a.iter().sum(); let t = asum + q;
                    let kappa = mul(mul(2 * kk, mul(kk + 2, kk + 1)), 2);
                    let mi: Vec<U> = (1..=2u128).map(|i| add(mul(t, mul(kappa, i)), 1)).collect();
                    let d = depths_def(kk, p, q, t, &mi);
                    // wrong: k_i by ceil-log, k_u by floor-log, k_0 without +1
                    let w1: Vec<u32> = mi.iter().map(|&x| ilog_ceil(g, mul(p, mul(mm, x)) / q)).collect();
                    let yu = cdiv_c(mul(mul(2 * mm, t), p), q);
                    let w2 = ilog_floor(g, yu);
                    let mmax = *mi.last().unwrap();
                    let y0 = mul(mul(mul(p, p), mul(kk, pw(mm, 3))), mmax) / q;
                    let w3 = ilog_ceil(g, y0);
                    (w1 != d.ki, w2 != d.ku, w3 != d.k0)
                });
                if let Some((x, y, z)) = r { cn += 1; if x { c1 += 1; } if y { c2 += 1; } if z { c3 += 1; } }
            }
            println!("controls (must differ from the definition): k_i by ceil-log differs in {}/{}; k_u by floor-log differs in {}/{}; k_0 without +1 differs in {}/{} (only when Y_0 is an exact power)", c1, cn, c2, cn, c3, cn);
        }
        "depths0" => {
            // targeted: Y_0 = floor(p^2 K M^3 m_max / q) at or next to an exact power of g (p=1, q = z K M^3 kappa m, T near z g^j)
            let (mut done, mut mism, mut hit_pow, mut hit_pm1, mut ctrl) = (0u64, 0u64, 0u64, 0u64, 0u64);
            for kk in 1u128..=8 { let mm = kk + 1; let g = kk + 2; for m in 1u128..=3 { for z in 1u128..=3 {
                let kappa = mul(mul(2 * kk, mul(kk + 2, kk + 1)), fact(m));
                let q = mul(mul(z, mul(kk, pw(mm, 3))), mul(kappa, m)); let p = 1u128;
                if !(mul(mul(p, mm), mm + 2) < 2 * q) { continue; }
                for j in 1u32..=40 { let gj = match g.checked_pow(j) { Some(x) => x, None => break }; let t0 = match gj.checked_mul(z) { Some(x) => x, None => break };
                    if t0 > (1u128 << 100) { break; }
                    if t0 < q { continue; }
                    for dt in 0u128..=6 { let t = t0 + dt - 3;
                        let r = run_catch(|| {
                            let mi: Vec<U> = (1..=m).map(|i| add(mul(t, mul(kappa, i)), 1)).collect();
                            let d = depths_closed(kk, p, q, t, &mi); let d2 = depths_def(kk, p, q, t, &mi);
                            let mmax = *mi.last().unwrap();
                            let y0 = mul(mul(mul(p, p), mul(kk, pw(mm, 3))), mmax) / q;
                            let isp = |y: U| { let mut gp = 1u128; loop { if gp == y { return true; } if gp > y { return false; } gp = mul(gp, g); } };
                            // control: k_0 without +1
                            let w3 = ilog_ceil(g, y0);
                            (d.ki == d2.ki && d.ku == d2.ku && d.k0 == d2.k0, isp(y0), isp(y0 + 1), w3 != d2.k0)
                        });
                        if let Some((ok, a1, a2, c3)) = r { done += 1; if !ok { mism += 1; } if a1 { hit_pow += 1; } if a2 { hit_pm1 += 1; } if c3 { ctrl += 1; } }
                    } } } } }
            println!("depths0 targeted: done={} mismatches={} | Y_0 exact power of g: {} ; Y_0+1 exact power: {} ; control k_0=ceil(log_g Y_0) (no +1) differs from definition in {} cases", done, mism, hit_pow, hit_pm1, ctrl);
        }
        "gapdepths" => {
            let n: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(5000);
            let (mut done, mut ovf, mut mism) = (0u64, 0u64, 0u64);
            for _ in 0..n {
                let kk = rng.range(1, 6) as U; let mm = kk + 1; let g = kk + 2;
                let q0 = rng.range(10, 400) as U; let p0 = rng.range(1, 3.min(q0 as u64)) as U; let gg = gcd(p0, q0); let (p, q) = (p0 / gg, q0 / gg);
                // eps = p/q must be < 1/M ... and eps' in [eps, g eps), eps' < 2/(M(M+2))
                if !(mul(mul(p, mm), mm + 2) < 2 * q) { continue; }
                let q2 = rng.range(10, 600) as U; let p2 = rng.range(1, (q2 as u64) / 2 + 1) as U;
                let gg = gcd(p2, q2); let (p2, q2) = (p2 / gg, q2 / gg);
                // eps <= eps' < g eps   : p/q <= p2/q2 < g p/q
                if !(mul(p, q2) <= mul(p2, q) && mul(p2, q) < mul(g, mul(p, q2))) { continue; }
                if !(mul(mul(p2, mm), mm + 2) < 2 * q2) { continue; }
                let m = rng.range(1, 3) as U; let asum: U = rng.range(2, 60) as U;
                let r = run_catch(|| {
                    // lambda = p2 q/(q2 p); D = g q2 p - p2 q ; R0 = 2 lambda m/(g-lambda) = 2 m p2 q / D
                    let d_ = mul(g, mul(q2, p)) - mul(p2, q);
                    // S = ceil(g R0) + m
                    let s = cdiv_c(mul(mul(g, 2 * m), mul(p2, q)), d_) + m;
                    if s > 22 { return None; }
                    let kappa = mul(mul(2 * kk, mul(kk + 1, kk + 2)), fact(s));
                    let t = asum + q;
                    // definitions by loops
                    // k_* = least k>=1 with R(k) >= R0 <=> g^k D >= 2 m p2 p M T kappa
                    let rhs = mul(mul(mul(2 * m, p2), mul(p, mm)), mul(t, kappa));
                    let mut k = 1u32; let mut gk = g; while !(mul(gk, d_) >= rhs) { gk = mul(gk, g); k += 1; }
                    let ks_def = k;
                    let ks_cl = ilog_ceil(g, cdiv_c(rhs, d_)).max(1);
                    // k_u least k>=0 : eps'/g^k <= 1/(2MT) <=> 2 M T p2 <= q2 g^k
                    let mut k = 0u32; let mut gk = 1u128; while !(mul(2 * mm, mul(t, p2)) <= mul(q2, gk)) { gk = mul(gk, g); k += 1; }
                    let ku_def = k; let ku_cl = ilog_ceil(g, cdiv_c(mul(2 * mm, mul(t, p2)), q2));
                    // k_0 least k : eps'/g^k < 1/(6M(M+1)T) and 4KM^2 p2 p < D g^k   (strict)
                    let mut k = 0u32; let mut gk = 1u128;
                    while !(mul(6 * mm * (mm + 1), mul(t, p2)) < mul(q2, gk) && mul(mul(4 * kk, mm * mm), mul(p2, p)) < mul(d_, gk)) { gk = mul(gk, g); k += 1; }
                    let k0_def = k;
                    let f1 = mul(6 * mm * (mm + 1), mul(t, p2)) / q2; let f2 = mul(mul(4 * kk, mm * mm), mul(p2, p)) / d_;
                    let k0_cl = ilog_ceil(g, f1.max(f2) + 1);
                    Some(ks_def == ks_cl && ku_def == ku_cl && k0_def == k0_cl)
                });
                match r { None => ovf += 1, Some(None) => ovf += 1, Some(Some(ok)) => { done += 1; if !ok { mism += 1; } } }
            }
            println!("gap depths: done={} skipped(overflow or S>22)={} mismatches={}", done, ovf, mism);
        }
        "reduce" => {
            // args: seed K p q Tmode list-of-a (comma sep per instance, ';' sep)  opts: strict(0/1) opt(0/1)
            let kk: U = args[3].parse().unwrap(); let p: U = args[4].parse().unwrap(); let q: U = args[5].parse().unwrap();
            let tm: u8 = args[6].parse().unwrap(); let strict = args[7] == "1"; let opt: u8 = args[8].parse().unwrap();
            let cap: u64 = args[9].parse().unwrap();
            for inst in args[10].split(';') {
                let a: Vec<U> = inst.split(',').map(|x| x.parse().unwrap()).collect();
                let want = partition_yes(&a);
                let r = run_catch(|| { let (i, d) = build(kk, p, q, &a, tm, opt); let t0 = std::time::Instant::now(); let res = decide(&i.v, i.dn, i.dd, strict, cap); (i.v.len(), *i.v.iter().max().unwrap(), d.ku, d.k0, d.ki.clone(), res, t0.elapsed().as_secs_f64()) });
                match r { None => println!("a={:?} OVERFLOW(not run)", a),
                    Some((n, mx, ku, k0, ki, res, secs)) => println!("K={} eps={}/{} T={} strict={} nosum={} a={:?} PARTITION={} |V|={} maxV={} bits={} k0={} ku={} ki={:?} decider={:?} agree={} ({:.1}s)", kk, p, q, if tm == 0 { "A+q" } else { "q(A+1)" }, strict, opt == 1, a, want, n, mx, 128 - mx.leading_zeros(), k0, ku, ki, res, match res { Some(b) => if opt == 1 { b } else { b == want }.to_string(), None => "CAP".to_string() }, secs) }
            }
        }
        "gap" => {
            // args: seed K p q p2 q2 kappa cap a-lists
            let kk: U = args[3].parse().unwrap(); let p: U = args[4].parse().unwrap(); let q: U = args[5].parse().unwrap();
            let p2: U = args[6].parse().unwrap(); let q2: U = args[7].parse().unwrap(); let kappa: U = args[8].parse().unwrap(); let cap: u64 = args[9].parse().unwrap();
            for inst in args[10].split(';') {
                let a: Vec<U> = inst.split(',').map(|x| x.parse().unwrap()).collect();
                let want = partition_yes(&a);
                let r = run_catch(|| {
                    let (i1, i2, info) = build_gap(kk, p, q, p2, q2, &a, kappa);
                    let t0 = std::time::Instant::now();
                    let r1 = decide(&i1.v, i1.dn, i1.dd, false, cap);
                    let r2 = decide(&i2.v, i2.dn, i2.dd, false, cap);
                    (info, r1, r2, t0.elapsed().as_secs_f64())
                });
                match r { None => println!("a={:?} OVERFLOW(not run)", a), Some((info, r1, r2, secs)) =>
                    println!("gap K={} delta=1/{}-{}/{} delta'=1/{}-{}/{} kappa={} a={:?} PARTITION={} ML>=delta:{:?} ML>=delta':{:?} OK={} | {} ({:.1}s)", kk, kk + 1, p, q, kk + 1, p2, q2, kappa, a, want, r1, r2,
                        match (r1, r2) { (Some(x), Some(y)) => if want { x && y } else { !y }.to_string(), _ => "CAP".into() }, info, secs) }
            }
        }
        "example" => {
            // F_{1/5} for j=1..3 and F_{1/4} for j=1,2, exact
            for (dn, dd, kmax) in [(1u128, 5u128, 3u128), (1, 4, 2)] {
                let speeds: Vec<U> = (1..=kmax).collect();
                let s = set_f(&speeds, dn, dd);
                let txt: Vec<String> = s.iter().map(|(a, b)| format!("[{}/{}, {}/{}]", a.n, a.d, b.n, b.d)).collect();
                println!("F_{{{}/{}}} (j<={}) on [0,1] = {}", dn, dd, kmax, txt.join(" U "));
            }
        }
        "chain" => {
            // Lemma chain: set equality on [0,1]; K, depth k, eps = r * 2/(M(M+2)), r = rn/rd
            let (mut cases, mut bad_in, mut bad_edge, mut cases_edge) = (0, 0, 0, 0);
            let mut ctrl_swap = 0; let mut ctrl_n = 0; let mut ctrl_depth0 = 0; let mut ctrl_d0n = 0;
            for kk in 1u128..=8 {
                let mm = kk + 1; let g = kk + 2;
                for k in 1u32..=3 {
                    if kk >= 6 && k > 2 { continue; }
                    for &(rn, rd) in &[(999u128, 1000u128), (9, 10), (3, 4), (1, 2), (1, 7), (1, 1)] {
                        // eps = rn/rd * 2/(M(M+2)) ; delta = 1/M - eps
                        let en = 2 * rn; let ed = mul(rd, mul(mm, mm + 2));
                        let (dn, dd) = sub_fr(1, mm, en, ed); // delta
                        let mut speeds = Vec::new();
                        for j in 1..=kk { let mut x = j; speeds.push(x); for _ in 0..k { x = mul(x, g); speeds.push(x); } }
                        let truth = set_f(&speeds, dn, dd);
                        // prediction
                        let mut pred: Vec<(Fr, Fr)> = Vec::new();
                        let gk = pw(g, k);
                        for a in 1..=kk { if gcd(a, mm) != 1 { continue; }
                            // j1 = inverse of a mod M in [1,K]
                            let mut j1 = 0; for j in 1..=kk { if (j * a) % mm == 1 % mm { j1 = j; } }
                            let j2 = mm - j1;
                            // a/M - eps/(j1 g^k) , a/M + eps/(j2 g^k)
                            let lo = fsub(Fr { n: a, d: mm }, Fr { n: en, d: mul(ed, mul(j1, gk)) });
                            let hi = fadd(Fr { n: a, d: mm }, Fr { n: en, d: mul(ed, mul(j2, gk)) });
                            pred.push((lo, hi)); }
                        pred.sort_by(|x, y| cmpf(x.0, y.0));
                        let eq = truth.len() == pred.len() && truth.iter().zip(pred.iter()).all(|(x, y)| cmpf(x.0, y.0) == Equal && cmpf(x.1, y.1) == Equal);
                        if rn < rd { cases += 1; if !eq { bad_in += 1; println!("MISMATCH in window K={} k={} r={}/{}", kk, k, rn, rd); } }
                        else { cases_edge += 1; if !eq { bad_edge += 1; } }
                        // control: swap j1,j2 (only for K>=2 and in window)
                        if rn < rd && kk >= 2 {
                            let mut pred2: Vec<(Fr, Fr)> = Vec::new();
                            for a in 1..=kk { if gcd(a, mm) != 1 { continue; }
                                let mut j1 = 0; for j in 1..=kk { if (j * a) % mm == 1 % mm { j1 = j; } }
                                let j2 = mm - j1;
                                let lo = fsub(Fr { n: a, d: mm }, Fr { n: en, d: mul(ed, mul(j2, gk)) });
                                let hi = fadd(Fr { n: a, d: mm }, Fr { n: en, d: mul(ed, mul(j1, gk)) });
                                pred2.push((lo, hi)); }
                            pred2.sort_by(|x, y| cmpf(x.0, y.0));
                            let eq2 = truth.len() == pred2.len() && truth.iter().zip(pred2.iter()).all(|(x, y)| cmpf(x.0, y.0) == Equal && cmpf(x.1, y.1) == Equal);
                            ctrl_n += 1; if !eq2 { ctrl_swap += 1; }
                        }
                    }
                }
                // depth 0 control at eps = 0.99 * 2/(M(M+2))
                let en = 2 * 99u128; let ed = mul(100, mul(mm, mm + 2)); let (dn, dd) = sub_fr(1, mm, en, ed);
                let speeds: Vec<U> = (1..=kk).collect(); let truth = set_f(&speeds, dn, dd);
                let mut pred = Vec::new();
                for a in 1..=kk { if gcd(a, mm) != 1 { continue; } let mut j1 = 0; for j in 1..=kk { if (j * a) % mm == 1 % mm { j1 = j; } } let j2 = mm - j1;
                    pred.push((fsub(Fr { n: a, d: mm }, Fr { n: en, d: mul(ed, j1) }), fadd(Fr { n: a, d: mm }, Fr { n: en, d: mul(ed, j2) }))); }
                pred.sort_by(|x, y| cmpf(x.0, y.0));
                let eq = truth.len() == pred.len() && truth.iter().zip(pred.iter()).all(|(x, y)| cmpf(x.0, y.0) == Equal && cmpf(x.1, y.1) == Equal);
                ctrl_d0n += 1; if !eq { ctrl_depth0 += 1; }
            }
            println!("chain lemma, K<=8, depths 1..3 (K>=6: <=2), eps in {{.999,.9,.75,.5,1/7}}*2/(M(M+2)): in-window cases={} set-equality failures={}", cases, bad_in);
            println!("at eps = 2/(M(M+2)) exactly: cases={} equality fails in {}", cases_edge, bad_edge);
            println!("control swap j1<->j2 (K>=2): differs in {}/{}; control depth-0 formula at 0.99*2/(M(M+2)): fails in {}/{}", ctrl_swap, ctrl_n, ctrl_depth0, ctrl_d0n);
        }
        "longclock" => {
            let (mut cases, mut fails, mut cn, mut cf, mut cn2, mut cf2) = (0, 0, 0, 0, 0, 0);
            for mm in 2u128..=9 { for cc in 1u128..=3 {
                for dn_ in [0u128, 1, 5] {
                    let nn = 2 * cc * mm + dn_;
                    if run_longclock(mm, cc, nn) { cases += 1; } else { cases += 1; fails += 1; println!("LONGCLOCK FAIL M={} C={} N={}", mm, cc, nn); }
                }
                // control: N too small
                if cc >= 2 { for nn in [cc * mm, 2 * cc * mm - 2, mm + 1, 12] { if nn >= 1 { cn += 1; if !run_longclock(mm, cc, nn) { cf += 1; } } } }
                if cc >= 2 { cn2 += 1; if !run_longclock_b(mm, cc, 2 * cc * mm, cc - 1) { cf2 += 1; } }
            } }
            println!("long clock lemma, M=2..9, C=1..3, N in {{2CM, 2CM+1, 2CM+5}}: cases={} failures={}", cases, fails);
            println!("control N in {{CM, 2CM-2, M+1, 12}} (C>=2): lemma conclusion fails in {}/{}; control b<=C-1 instead of 2C-1 (N=2CM): fails in {}/{}", cf, cn, cf2, cn2);
        }
        "lift" => {
            let n: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(20000);
            let (mut ok, mut skip, mut bad, mut cbad, mut cn) = (0u64, 0u64, 0u64, 0u64, 0u64);
            for _ in 0..n {
                let na = rng.range(1, 6) as usize; let mut set = Vec::new();
                while set.len() < na { let x = rng.range(1, 60) as U; if !set.contains(&x) { set.push(x); } }
                let l = rng.range(1, 12) as U; let kmul = rng.range(1, 3) as U; let rq = rng.range(1, 50) as U;
                let r = run_catch(|| {
                    let mut q = mul(mul(2, l), kmul);
                    for i in 0..set.len() { for j in i + 1..set.len() { let d = if set[i] > set[j] { set[i] - set[j] } else { set[j] - set[i] }; q = mul(q, d); } }
                    let mut v: Vec<U> = vec![mul(q, l)]; for &a in set.iter() { v.push(add(mul(q, a), 1)); }
                    let mut pc = true; for i in 0..v.len() { for j in i + 1..v.len() { if gcd(v[i], v[j]) != 1 { pc = false; } } }
                    let ev = v.iter().filter(|x| *x % 2 == 0).count();
                    // control: Q = unrelated even multiple of l
                    let q2 = mul(mul(2, l), rq);
                    let mut v2: Vec<U> = vec![mul(q2, l)]; for &a in set.iter() { v2.push(add(mul(q2, a), 1)); }
                    let mut pc2 = true; for i in 0..v2.len() { for j in i + 1..v2.len() { if gcd(v2[i], v2[j]) != 1 { pc2 = false; } } }
                    (pc && ev == 1, pc2)
                });
                match r { None => skip += 1, Some((good, pc2)) => { ok += 1; if !good { bad += 1; } cn += 1; if !pc2 { cbad += 1; } } }
            }
            println!("lifting lemma: {} random (A,l) sets, overflow-skipped {}, violations of 'pairwise coprime and exactly one even': {}", ok, skip, bad);
            println!("control (Q an unrelated even multiple of l): not pairwise coprime in {}/{}", cbad, cn);
        }
        _ => println!("unknown mode"),
    }
    }).unwrap();
    h.join().unwrap();
}
// delta = 1/m - en/ed as (num,den)
fn sub_fr(a: U, b: U, en: U, ed: U) -> (U, U) { // a/b - en/ed
    let n = mul(a, ed) - mul(en, b); let d = mul(b, ed); let g = gcd(n, d); (n / g, d / g)
}
fn fsub(x: Fr, y: Fr) -> Fr { let n = mul(x.n, y.d) - mul(y.n, x.d); fr(n, mul(x.d, y.d)) }
fn fadd(x: Fr, y: Fr) -> Fr { let n = add(mul(x.n, y.d), mul(y.n, x.d)); fr(n, mul(x.d, y.d)) }
// Lemma long clock: all components of {x: ||jx|| >= 1/(CM), j<=N, M !| j} lie inside balls |x - a/(Mb)| < 1/(MbN), b <= 2C-1, gcd(a,Mb)=1
fn run_longclock(mm: U, cc: U, nn: U) -> bool { run_longclock_b(mm, cc, nn, 2 * cc - 1) }
fn run_longclock_b(mm: U, cc: U, nn: U, bmax: U) -> bool {
    let speeds: Vec<U> = (1..=nn).filter(|j| j % mm != 0).collect();
    let set = set_f(&speeds, 1, cc * mm);
    let mut balls: Vec<(Fr, Fr)> = Vec::new();
    for b in 1..=bmax { let den = mm * b; for a in 0..=den { if gcd(a, den) != 1 { continue; } let c = Fr { n: a, d: den }; let r = Fr { n: 1, d: mul(den, nn) };
        let lo = if a * 1 == 0 { Fr { n: 0, d: 1 } } else { fsub_signed(c, r).0 }; let _ = lo; balls.push((c, r)); } }
    for &(lo, hi) in set.iter() {
        let mut inside = false;
        for &(c, r) in balls.iter() {
            // lo > c - r  and hi < c + r  (open ball): |lo - c| < r and |hi - c| < r
            if abs_diff_lt(lo, c, r) && abs_diff_lt(hi, c, r) { inside = true; break; }
        }
        if !inside { return false; }
    }
    true
}
fn fsub_signed(x: Fr, y: Fr) -> (Fr, bool) { // returns |x-y| and whether x>=y
    let l = mul(x.n, y.d); let r = mul(y.n, x.d); let d = mul(x.d, y.d);
    if l >= r { (fr(l - r, d), true) } else { (fr(r - l, d), false) }
}
fn abs_diff_lt(x: Fr, c: Fr, r: Fr) -> bool { let (d, _) = fsub_signed(x, c); cmpf(d, r) == Less }
