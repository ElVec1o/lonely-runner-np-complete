// chain lemma check independent exact check of the "Chain, extended range" lemma. Exact rationals on i128 with checked ops.
use std::panic;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct R { n: i128, d: i128 }
fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn ov() -> ! { panic!("OVERFLOW") }
fn mk(n: i128, d: i128) -> R {
    let g = gcd(n, d).max(1);
    let (mut n, mut d) = (n / g, d / g);
    if d < 0 { n = n.checked_neg().unwrap_or_else(|| ov()); d = d.checked_neg().unwrap_or_else(|| ov()); }
    R { n, d }
}
fn ri(n: i128) -> R { R { n, d: 1 } }
fn add(a: R, b: R) -> R {
    let x = a.n.checked_mul(b.d).unwrap_or_else(|| ov());
    let y = b.n.checked_mul(a.d).unwrap_or_else(|| ov());
    let d = a.d.checked_mul(b.d).unwrap_or_else(|| ov());
    mk(x.checked_add(y).unwrap_or_else(|| ov()), d)
}
fn neg(a: R) -> R { R { n: -a.n, d: a.d } }
fn sub(a: R, b: R) -> R { add(a, neg(b)) }
fn mul(a: R, b: R) -> R { mk(a.n.checked_mul(b.n).unwrap_or_else(|| ov()), a.d.checked_mul(b.d).unwrap_or_else(|| ov())) }
fn div(a: R, b: R) -> R { mk(a.n.checked_mul(b.d).unwrap_or_else(|| ov()), a.d.checked_mul(b.n).unwrap_or_else(|| ov())) }
fn cmp(a: R, b: R) -> std::cmp::Ordering {
    let x = a.n.checked_mul(b.d).unwrap_or_else(|| ov());
    let y = b.n.checked_mul(a.d).unwrap_or_else(|| ov());
    x.cmp(&y)
}
fn lt(a: R, b: R) -> bool { cmp(a, b) == std::cmp::Ordering::Less }
fn le(a: R, b: R) -> bool { cmp(a, b) != std::cmp::Ordering::Greater }
fn floor(a: R) -> i128 { a.n.div_euclid(a.d) }
fn ceil(a: R) -> i128 { -floor(neg(a)) }
fn rmax(a: R, b: R) -> R { if lt(a, b) { b } else { a } }
fn rmin(a: R, b: R) -> R { if lt(a, b) { a } else { b } }

type Iv = (R, R);
fn push_merge(v: &mut Vec<Iv>, lo: R, hi: R) {
    if let Some(last) = v.last_mut() {
        if le(lo, last.1) { if lt(last.1, hi) { last.1 = hi; } return; }
    }
    v.push((lo, hi));
}
// intersect sorted disjoint S with {x: dist(n x) >= delta}
fn intersect(s: &Vec<Iv>, n: i128, delta: R) -> Vec<Iv> {
    let nr = ri(n);
    let mut out: Vec<Iv> = Vec::new();
    for &(l, r) in s {
        let mlo = ceil(add(sub(mul(nr, l), ri(1)), delta));
        let mhi = floor(sub(mul(nr, r), delta));
        let mut m = mlo;
        while m <= mhi {
            let cl = div(add(ri(m), delta), nr);
            let ch = div(sub(ri(m + 1), delta), nr);
            let lo = rmax(l, cl);
            let hi = rmin(r, ch);
            if le(lo, hi) { push_merge(&mut out, lo, hi); }
            m += 1;
            if out.len() > 3_000_000 { panic!("TOOBIG"); }
        }
    }
    out
}
fn truth(k_units: i128, h: i128, depth: u32, delta: R) -> Vec<Iv> {
    let mut s: Vec<Iv> = vec![(ri(0), ri(1))];
    let mut pw: i128 = 1;
    for _i in 0..=depth {
        for j in 1..=k_units {
            let n = j.checked_mul(pw).unwrap_or_else(|| ov());
            s = intersect(&s, n, delta);
        }
        pw = pw.checked_mul(h).unwrap_or_else(|| ov());
    }
    s
}
fn modinv(a: i128, m: i128) -> i128 { for j in 1..m { if (a * j) % m == 1 { return j; } } 0 }
// predicted union; swap = swap j1,j2 (control); scale_depth = exponent used for g^k
fn predict(k_units: i128, g: i128, depth: u32, eps: R, swap: bool) -> Vec<Iv> {
    let m = k_units + 1;
    let mut v: Vec<Iv> = Vec::new();
    let gk = ri(g.checked_pow(depth).unwrap_or_else(|| ov()));
    for a in 1..=k_units {
        if gcd(a, m) != 1 { continue; }
        let mut j1 = modinv(a, m);
        let mut j2 = m - j1;
        if swap { std::mem::swap(&mut j1, &mut j2); }
        let c = mk(a, m);
        let lo = sub(c, div(eps, mul(ri(j1), gk)));
        let hi = add(c, div(eps, mul(ri(j2), gk)));
        push_merge(&mut v, lo, hi);
    }
    v
}
fn show(v: &Vec<Iv>) -> String {
    v.iter().take(6).map(|(a, b)| format!("[{}/{},{}/{}]", a.n, a.d, b.n, b.d)).collect::<Vec<_>>().join(" ")
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let args: Vec<String> = std::env::args().collect();
    let kmax: i128 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(12);
    let dmax: u32 = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(6);
    // r = fraction of eps_max = 2/(M(M+2)); in-window values then beyond-window values
    let inside: Vec<(i128, i128)> = vec![(1, 1000), (1, 50), (1, 10), (1, 3), (1, 2), (2, 3), (3, 4), (9, 10), (99, 100), (999, 1000), (9999, 10000), (99999, 100000), (999999, 1000000)];
    // ratio to the old window 1/(M(M+1)): extra in-window checks at exact old endpoint and just beyond, given as eps directly below
    let beyond: Vec<(i128, i128)> = vec![(1, 1), (1000001, 1000000), (10001, 10000), (1001, 1000), (101, 100), (21, 20), (11, 10), (5, 4), (3, 2), (2, 1)];
    let (mut in_ok, mut in_bad, mut in_skip) = (0u32, 0u32, 0u32);
    let (mut bd_fail, mut bd_pass, mut bd_skip) = (0u32, 0u32, 0u32);
    let (mut sw_flip, mut sw_tot, mut mu_flip, mut mu_tot, mut k0_flip, mut k0_tot, mut sc_flip, mut sc_tot) = (0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
    for kk in 1..=kmax {
        let m = kk + 1;
        let g = kk + 2;
        let emax = mk(2, m * (m + 2));
        let mut first_fail_line = String::new();
        for depth in 1..=dmax {
            // cost guard: g^depth * K must fit comfortably
            let mut mult: i128 = kk;
            for _ in 0..depth { mult = mult.saturating_mul(g); }
            if mult > 200_000_000 { continue; }
            // in-window
            let mut cases: Vec<(R, bool)> = vec![];
            for &(p, q) in &inside { cases.push((mul(emax, mk(p, q)), true)); }
            // old window endpoint 1/(M(M+1)) (inside window for all K>=1: 1/(M(M+1)) < 2/(M(M+2)) iff M+2<2M+2)
            cases.push((mk(1, m * (m + 1)), true));
            for &(p, q) in &beyond {
                let e = mul(emax, mk(p, q));
                if lt(e, mk(1, m)) { cases.push((e, false)); }
            }
            for (eps, inwin) in cases {
                let delta = sub(mk(1, m), eps);
                let res = panic::catch_unwind(|| {
                    let t = truth(kk, g, depth, delta);
                    let p = predict(kk, g, depth, eps, false);
                    (t == p, t, p)
                });
                match res {
                    Err(_) => { if inwin { in_skip += 1 } else { bd_skip += 1 } }
                    Ok((eq, t, p)) => {
                        if inwin {
                            if eq { in_ok += 1 } else { in_bad += 1; println!("IN-WINDOW MISMATCH K={} depth={} eps={}/{} truth={} pred={}", kk, depth, eps.n, eps.d, show(&t), show(&p)); }
                            // controls only on in-window cases
                            if kk >= 2 {
                                sw_tot += 1;
                                let ps = predict(kk, g, depth, eps, true);
                                if ps != t { sw_flip += 1 }
                            }
                            // wrong multiplier: truth built with h != g, compare to prediction at g
                            for h in [2 * m + 1, g + 1] {
                                let r2 = panic::catch_unwind(|| truth(kk, h, depth, delta));
                                if let Ok(t2) = r2 { mu_tot += 1; if t2 != p { mu_flip += 1 } }
                            }
                            // wrong depth scaling
                            if depth >= 1 {
                                sc_tot += 1;
                                let pw = predict(kk, g, depth - 1, eps, false);
                                if pw != t { sc_flip += 1 }
                            }
                        } else {
                            if eq { bd_pass += 1 } else { bd_fail += 1; if first_fail_line.is_empty() { first_fail_line = format!("K={} depth={} eps/eps_max={}/{}", kk, depth, eps.n * 0 + (div(eps, emax)).n, (div(eps, emax)).d); } }
                        }
                    }
                }
            }
            // depth-0 control inside the open window below 1/(K+2) (lemma excludes k=0)
            {
                let eps = mul(emax, mk(99, 100)); // delta close to 1/(K+3)
                let delta = sub(mk(1, m), eps);
                let r0 = panic::catch_unwind(|| (truth(kk, g, 0, delta), predict(kk, g, 0, eps, false)));
                if let Ok((t0, p0)) = r0 { k0_tot += 1; if t0 != p0 { k0_flip += 1 } }
            }
        }
        println!("K={} done; first beyond-window failure: {}", kk, first_fail_line);
    }

    // random in-window and just-beyond fractions
    let mut st: u64 = 88172645463325252;
    let mut nxt = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
    let (mut rin_ok, mut rin_bad, mut rout_fail, mut rout_pass) = (0u32, 0u32, 0u32, 0u32);
    for kk in 1..=9i128 { let m = kk + 1; let g = kk + 2; let emax = mk(2, m * (m + 2));
        for depth in 1..=4u32 { for _ in 0..40 {
            let q = (nxt() % 990 + 10) as i128; let p = (nxt() % (q as u64 * 2)) as i128 + 1; // r = p/q in (0,2]
            let r = mk(p, q); let eps = mul(emax, r);
            if !lt(eps, mk(1, m)) { continue; }
            let delta = sub(mk(1, m), eps);
            let res = panic::catch_unwind(|| truth(kk, g, depth, delta) == predict(kk, g, depth, eps, false));
            if let Ok(eq) = res {
                if lt(r, ri(1)) { if eq { rin_ok += 1 } else { rin_bad += 1; println!("RANDOM IN-WINDOW MISMATCH K={} d={} r={}/{}", kk, depth, p, q) } }
                else { if eq { rout_pass += 1 } else { rout_fail += 1 } }
            }
        } } }
    println!("RANDOM r in (0,2]: in-window ok={} MISMATCH={}; r>=1: fail={} pass={}", rin_ok, rin_bad, rout_fail, rout_pass);
    println!("SUMMARY in-window: ok={} MISMATCH={} skipped(overflow/cap)={}", in_ok, in_bad, in_skip);
    println!("SUMMARY beyond-window: lemma-fails={} lemma-still-passes={} skipped={}", bd_fail, bd_pass, bd_skip);
    println!("CONTROL swap j1/j2 (K>=2): flips {}/{}", sw_flip, sw_tot);
    println!("CONTROL wrong multiplier (2M+1, g+1): flips {}/{}", mu_flip, mu_tot);
    println!("CONTROL wrong depth scaling g^(k-1): flips {}/{}", sc_flip, sc_tot);
    println!("CONTROL depth 0 (eps=0.99 emax): lemma fails {}/{}", k0_flip, k0_tot);
}
