// All-shifts quantity MLforall(V) = min_s max_t min_i dist(t v_i + s_i).  Own method: exact f(s) at rational s,
// grid search for exact upper bounds (witness), Lipschitz branch and bound in the sup norm for certified lower bounds.
use crate::*;

// f(s) = max_t min_i dist(t v_i + sn_i / dd), exact; returns (num, den) unnormalised
fn feval(v: &[I], sn: &[I], dd: I) -> (I, I) {
    let n = v.len(); let (mut bn, mut bd): (I, I) = (0, 1);
    for i in 0..n { for j in 0..n { if i == j { continue; }
        let w = v[i] + v[j]; let den = mul(dd, w);
        for m in 0..(w + 2) {
            let tnum = mul(m, dd) - sn[i] - sn[j];
            if tnum < 0 || tnum >= den { continue; }
            let mut mn = den; // min numerator over k
            for k in 0..n { let x = add(mul(tnum, v[k]), mul(sn[k], w)).rem_euclid(den); let d = x.min(den - x); if d < mn { mn = d; if mul(mn, bd) <= mul(bn, den) { break; } } }
            if mul(mn, bd) > mul(bn, den) { bn = mn; bd = den; }
        }
    } }
    for i in 0..n { // peaks of a single runner
        let den = mul(2 * dd, v[i]);
        for a in 0..v[i] {
            let tnum = mul(2 * a + 1, dd) - 2 * sn[i]; if tnum < 0 || tnum >= den { continue; }
            let mut mn = den;
            for k in 0..n { let x = add(mul(tnum, v[k]), mul(2 * sn[k], v[i])).rem_euclid(den); let d = x.min(den - x); if d < mn { mn = d; if mul(mn, bd) <= mul(bn, den) { break; } } }
            if mul(mn, bd) > mul(bn, den) { bn = mn; bd = den; }
        }
    }
    (bn, bd)
}
fn fr(x: (I, I)) -> Fr { Fr::new(x.0, x.1) }

fn grid_min(v: &[I], dmax: I, dmin: I) -> (Fr, I, Vec<I>) {
    let n = v.len(); let mut best = Fr::int(1); let mut bd = 0; let mut bs = vec![0; n];
    for d in dmin..=dmax {
        let mut sn = vec![0 as I; n];
        loop {
            let f = fr(feval(v, &sn, d));
            if f.lt(best) { best = f; bd = d; bs = sn.clone(); }
            // increment odometer on coordinates 1..n
            let mut k = 1; while k < n { sn[k] += 1; if sn[k] < d { break; } sn[k] = 0; k += 1; }
            if k >= n { break; }
        }
    }
    (best, bd, bs)
}

// branch and bound, returns (LB, UB, cells)
fn bnb(v: &[I], ub0: Fr, tolexp: u32) -> (Fr, Fr, u64) {
    let n = v.len(); let tol = Fr::new(1, 1 << tolexp);
    let mut ub = ub0; let mut lbmin = Fr::int(1); let mut cells = 0u64;
    let mut stack: Vec<(u32, Vec<I>)> = vec![(0, vec![1; n - 1])];
    while let Some((l, c)) = stack.pop() {
        cells += 1;
        let dc: I = 1 << (l + 1); let h = Fr::new(1, dc);
        let mut sn = vec![0 as I]; sn.extend(c.iter());
        let f = fr(feval(v, &sn, dc));
        if f.lt(ub) { ub = f; }
        if f.sub(h).ge(ub.sub(tol)) { continue; }
        if h.le(tol) { let l0 = f.sub(h); if l0.lt(lbmin) { lbmin = l0; } continue; }
        let k = n - 1; for mask in 0..(1u32 << k) {
            let ch: Vec<I> = (0..k).map(|i| 2 * c[i] + if (mask >> i) & 1 == 1 { 1 } else { -1 }).collect();
            stack.push((l + 1, ch));
        }
    }
    let lb = { let a = ub.sub(tol); if lbmin.lt(a) { lbmin } else { a } };
    (lb, ub, cells)
}

fn ml_zero(v: &[I]) -> Fr { fr(feval(v, &vec![0; v.len()], 1)) }

fn parse(s: &str) -> Fr { let p: Vec<&str> = s.split('/').collect(); Fr::new(p[0].parse().unwrap(), if p.len() > 1 { p[1].parse().unwrap() } else { 1 }) }

fn report(v: &[I], dmax: I, tolexp: u32, claim: Option<Fr>) -> (Fr, Fr, Fr) {
    let (ub, d, sn) = grid_min(v, dmax, 1);
    let (lb, ub2, cells) = bnb(v, ub, tolexp);
    let ml = ml_zero(v);
    let inside = claim.map(|c| c.ge(lb) && c.le(ub2)); let eq = claim.map(|c| c.cmp(ub2) == std::cmp::Ordering::Equal);
    println!("{:?}: UB={} ({}) witness s=[{:?}]/{}  LB={} cells={}  ML={}  claim={} inside={:?} UB==claim={:?}", v, ub2.show(), ub2.dec(6), sn, d, lb.dec(6), cells, ml.show(), claim.map(|c| c.show()).unwrap_or("-".into()), inside, eq);
    (lb, ub2, ml)
}

pub fn run(a: &[String]) {
    let mode = a[0].as_str();
    match mode {
        "pairs" => {
            let (mut ok, mut ctrl_rej, mut ctrl_tot, mut exact) = (0, 0, 0, 0);
            for x in 1..=12 as I { for y in x..=12 as I {
                let g = gcd(x, y); let f = Fr::new(x + y - g, 2 * (x + y));
                let (ub, _, _) = grid_min(&[x, y], 4 * (x + y), 1);
                let (lb, ub2, _) = bnb(&[x, y], ub, 12);
                if f.ge(lb) && f.le(ub2) { ok += 1; } else { println!("PAIR MISMATCH {} {}: formula {} interval [{},{}]", x, y, f.show(), lb.dec(6), ub2.dec(6)); }
                if ub2.cmp(f) == std::cmp::Ordering::Equal { exact += 1; }
                if g > 1 { ctrl_tot += 1; let fc = Fr::new(x + y - 1, 2 * (x + y)); if !(fc.ge(lb) && fc.le(ub2)) { ctrl_rej += 1; } }
            }}
            println!("two-speed formula 1/2 - gcd/(2(a+b)): in certified interval {} of 78; UB equals the formula exactly {} of 78; control (gcd dropped) rejected {} of {} non-coprime pairs", ok, exact, ctrl_rej, ctrl_tot);
        }
        "batch" => {
            // each argument: "v1,v2,..:claim:dmax:tolexp"
            for s in &a[1..] {
                let p: Vec<&str> = s.split(':').collect();
                let v: Vec<I> = p[0].split(',').map(|x| x.parse().unwrap()).collect();
                let claim = if p[1] == "-" { None } else { Some(parse(p[1])) };
                report(&v, p[2].parse().unwrap(), p[3].parse().unwrap(), claim);
            }
        }
        "a3" => {
            // triples (a,b,a+b), a<b coprime, b<=bmax : conjecture A3
            let bmax: I = a[1].parse().unwrap(); let dmax: I = a[2].parse().unwrap(); let tolexp: u32 = a[3].parse().unwrap();
            let (mut agree, mut tot) = (0, 0);
            for x in 1..=bmax { for y in x + 1..=bmax {
                if gcd(x, y) != 1 { continue; }
                let v = [x, y, x + y]; let (ub, _, _) = grid_min(&v, dmax, 1); let (lb, ub2, _) = bnb(&v, ub, tolexp); let ml = ml_zero(&v);
                let three = (x * y * (x + y)) % 3 == 0;
                let equalish = ub2.cmp(ml) == std::cmp::Ordering::Equal; // grid found nothing below ML
                let strict = ub2.lt(ml);
                let pred_ok = if three { equalish } else { ml.cmp(Fr::new(1, 3)) == std::cmp::Ordering::Equal && strict };
                tot += 1; if pred_ok { agree += 1; }
                println!("({},{},{}): 3 divides one: {}  ML={}  MLforall in [{}, {}] ({})  {}", x, y, x + y, three, ml.show(), lb.dec(5), ub2.dec(5), ub2.show(), if pred_ok { "A3 ok" } else { "A3 FAILS" });
            }}
            println!("A3 prediction agrees in {} of {}", agree, tot);
        }
        "a4" => {
            let cmax: I = a[1].parse().unwrap(); let dmax: I = a[2].parse().unwrap();
            let mut best = Fr::int(1); let mut list: Vec<(Fr, Vec<I>)> = vec![];
            for x in 1..=cmax { for y in x + 1..=cmax { for z in y + 1..=cmax {
                if gcd(gcd(x, y), z) != 1 { continue; }
                let v = [x, y, z]; let (ub, _, _) = grid_min(&v, dmax, 1);
                if ub.lt(best) { best = ub; } list.push((ub, v.to_vec()));
            }}}
            list.sort_by(|p, q| p.0.cmp(q.0));
            println!("triples up to {}: {} sets; smallest grid upper bounds:", cmax, list.len());
            for (u, v) in list.iter().take(8) { println!("  {:?} UB={} ({})", v, u.show(), u.dec(5)); }
            println!("minimum UB = {}", best.show());
        }
        _ => println!("shifts modes: pairs batch a3 a4"),
    }
}
