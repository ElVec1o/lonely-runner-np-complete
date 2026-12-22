// exact checks. i128 arithmetic, overflow checks on.
use std::collections::BTreeSet;
type Fr = (i128, i128); // num, den (den>0), reduced
fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn fr(n: i128, d: i128) -> Fr { let g = gcd(n, d); let (mut n, mut d) = (n / g.max(1), d / g.max(1)); if d < 0 { n = -n; d = -d; } (n, d) }
fn lt(a: Fr, b: Fr) -> bool { a.0 * b.1 < b.0 * a.1 }
fn le(a: Fr, b: Fr) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn add(a: Fr, b: Fr) -> Fr { fr(a.0 * b.1 + b.0 * a.1, a.1 * b.1) }
fn sub(a: Fr, b: Fr) -> Fr { fr(a.0 * b.1 - b.0 * a.1, a.1 * b.1) }
fn mul(a: Fr, b: Fr) -> Fr { fr(a.0 * b.0, a.1 * b.1) }
fn dv(a: Fr, b: Fr) -> Fr { fr(a.0 * b.1, a.1 * b.0) }
// dist to nearest integer of (n/d)*v
fn fdist(n: i128, d: i128, v: i128) -> Fr { let r = (n * v).rem_euclid(d); fr(r.min(d - r), d) }
fn f_at(vs: &[i128], n: i128, d: i128) -> Fr { let mut m = (1i128, 1i128); for &v in vs { let x = fdist(n, d, v); if lt(x, m) { m = x; } } m }
// all candidate times k/s, 0<=k<s, s=v+v'
fn ml(vs: &[i128]) -> (Fr, Vec<(i128, i128)>) {
    let mut best = (0i128, 1i128); let mut arg = vec![];
    let mut seen = BTreeSet::new();
    for i in 0..vs.len() { for j in i..vs.len() { let s = vs[i] + vs[j]; for k in 0..s { let t = fr(k, s); if !seen.insert(t) { continue; } let f = f_at(vs, t.0, t.1);
        if lt(best, f) { best = f; arg.clear(); arg.push(t); } else if f == best { arg.push(t); } } } }
    (best, arg)
}
fn is_local_max(vs: &[i128], n: i128, d: i128) -> Option<(Fr, i128)> {
    // returns (lambda, w = max{v: tv = -lambda}) if t is local max with positive value
    let f = f_at(vs, n, d); if f.0 == 0 { return None; }
    let (m, s) = f; // f = m/s ; positions r/d
    let mm = m * d / s; // numerator at denominator d: f = mm/d
    assert_eq!(mm * s, m * d);
    let mut plus = false; let mut minus_w: Option<i128> = None;
    for &v in vs { let r = (n * v).rem_euclid(d); if r == mm { plus = true; } if r == (d - mm).rem_euclid(d) { minus_w = Some(minus_w.map_or(v, |w| w.max(v))); } }
    if plus && minus_w.is_some() { Some((f, minus_w.unwrap())) } else { None }
}
fn psi_max(vs: &[i128], x: i128) -> Fr {
    let mut best = (0i128, 1i128);
    let mut seen = BTreeSet::new();
    for i in 0..vs.len() { for j in i..vs.len() { let s = vs[i] + vs[j]; for k in 0..s { let t = fr(k, s); if !seen.insert(t) { continue; }
        if let Some((lam, w)) = is_local_max(vs, t.0, t.1) {
            let (n, d) = t; // rho = rep of x t in (-1/2,1/2]
            let mut r = (x * n).rem_euclid(d); if 2 * r > d { r -= d; }
            let rho = fr(r, d);
            let p = if le(lam, (rho.0.abs(), rho.1)) { lam } else {
                // (lam x + rho w)/(x+w)
                dv(add(mul(lam, (x, 1)), mul(rho, (w, 1))), (x + w, 1)) };
            if lt(best, p) { best = p; } } } } }
    best
}

fn binom(n: i128, k: i128) -> i128 { if k < 0 || k > n { return 0; } let mut r: i128 = 1; for i in 0..k { r = r * (n - i) / (i + 1); } r }
fn mobius(mut d: i128) -> i128 { let mut m = 1; let mut p = 2; while p * p <= d { if d % p == 0 { d /= p; if d % p == 0 { return 0; } m = -m; } p += 1; } if d > 1 { m = -m; } m }
// scan: returns (exceeds, max_found) ; exceeds=true as soon as some candidate time has f > thr
fn scan(vs: &[i128], thr: Fr) -> (bool, Fr) {
    // fast integer pre-test: exceeds iff some candidate time has f > thr
    let (tn, td) = thr; let mut fast_exceed = false;
    'outer: for i in 0..vs.len() { for j in i..vs.len() { let s = vs[i] + vs[j]; for k in 1..=s/2 {
        let mut ok = true;
        for &v in vs { let r = (k * v) % s; let m = r.min(s - r); if m * td <= tn * s { ok = false; break; } }
        if ok { fast_exceed = true; break 'outer; } } } }
    if fast_exceed { return (true, (0, 1)); }
    let mut sums: Vec<i128> = vec![]; for i in 0..vs.len() { for j in i..vs.len() { sums.push(vs[i]+vs[j]); } }
    sums.sort(); sums.dedup();
    let mut best = (0i128,1i128);
    for &s in &sums { for k in 1..=s/2 { let f = f_at(vs, k, s); if lt(thr, f) { return (true, f); } if lt(best, f) { best = f; } } }
    (false, best)
}
struct Cfg { n: usize, h: i128, thr: Fr, primitive_only: bool }
fn dfs(cfg: &Cfg, cur: &mut Vec<i128>, start: i128, g: i128, cover: u32, full: u32, stats: &mut Stats) {
    if cur.len() == cfg.n {
        if cover != full { return; }
        if cfg.primitive_only && g != 1 { return; }
        stats.n1 += 1;
        let (ex, best) = scan(cur, cfg.thr);
        if !ex { stats.surv += 1; 
            // exact ML = best (scan covered all candidate times with k<=s/2)
            if best == (1, (cfg.n as i128)+1) { stats.tight += 1; if stats.tight_list.len() < 40 { stats.tight_list.push(cur.clone()); } }
            else if lt((1, (cfg.n as i128)+1), best) { { let e = stats.vals.entry(best).or_insert((0, cur.clone())); e.0 += 1; } if stats.min_above.is_none() || lt(best, stats.min_above.unwrap()) { stats.min_above = Some(best); stats.min_sets.clear(); }
                 if Some(best) == stats.min_above { stats.min_sets.push(cur.clone()); } }
            else { stats.below += 1; }
        }
        return;
    }
    let rem = cfg.n - cur.len();
    for v in start..=(cfg.h - (rem as i128) + 1) {
        let mut c = cover; for m in 2..=(cfg.n as i128) { if v % m == 0 { c |= 1 << m; } }
        cur.push(v); dfs(cfg, cur, v + 1, gcd(g, v), c, full, stats); cur.pop();
    }
}
#[derive(Default)] struct Stats { vals: std::collections::BTreeMap<(i128,i128), (u64, Vec<i128>)>, n1: u64, surv: u64, tight: u64, below: u64, min_above: Option<Fr>, min_sets: Vec<Vec<i128>>, tight_list: Vec<Vec<i128>> }
fn show(a: Fr) -> String { format!("{}/{}", a.0, a.1) }
struct Rng(u64); impl Rng { fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } }
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args[1].as_str();
    match mode {
        "sets" => {
            for vs in [vec![1i128,5,6,11,16,17], vec![1,2,3,4,5,7,18], vec![1,5], vec![1,5,6], vec![1,3,4,7], vec![1,3,4,5,7], vec![1,3,4,7,5], vec![5,6,11,17,23,28], vec![1,3,4,5,7,13,18], vec![1,3,4,5,7,11,30], vec![8,3,11,19]] {
                let (m, arg) = ml(&vs);
                println!("{:?} ML={} nargmax={} first={:?}", vs, show(m), arg.len(), arg.iter().take(3).collect::<Vec<_>>());
            }
            // candidate counts and top values for V6, V7 (times k/(v+v') with 0<k<=(v+v')/2)
            for vs in [vec![1i128,5,6,11,16,17], vec![1,2,3,4,5,7,18]] {
                let mut times = BTreeSet::new(); let mut pairs = 0; let mut seen_pairs=BTreeSet::new();
                for i in 0..vs.len() { for j in i..vs.len() { let s = vs[i]+vs[j]; for k in 1..=s/2 { times.insert(fr(k,s)); seen_pairs.insert((k,s)); pairs+=1; } } }
                let mut vals: Vec<Fr> = times.iter().map(|t| f_at(&vs,t.0,t.1)).collect();
                vals.sort_by(|a,b| (a.0*b.1).cmp(&(b.0*a.1))); vals.dedup(); vals.reverse();
                println!("{:?}: distinct times {} (k,s) pairs {} distinct s {} ; top values {:?}", vs, times.len(), pairs, vs.iter().flat_map(|a| vs.iter().map(move |b| a+b)).collect::<BTreeSet<_>>().len(), vals.iter().take(7).map(|a| show(*a)).collect::<Vec<_>>());
            }
        }
        "onefast" => {
            // Remark onefast (1): ML({1,3,4,7} u {5}) and the law's prediction
            let v = vec![1i128,3,4,7]; for x in [5i128, 6, 8, 9, 10, 11, 12, 13, 14, 20, 98, 99, 100] {
                let mut w = v.clone(); if !w.contains(&x) { w.push(x); }
                let (m, _) = ml(&w); let p = psi_max(&v, x);
                println!("x={} ML(V+x)={} maxPsi={} {}", x, show(m), show(p), if m==p {"equal"} else {"DIFFER"});
            }
            // random law test
            let mut rng = Rng(88172645463325252u64); let mut bad_c = 0; let mut tot_c = 0; let mut bad_a = 0; let mut tot_a = 0;
            for _ in 0..4000 {
                let n = 2 + (rng.n() % 4) as usize; let hmax = 8 + (rng.n() % 10) as i128;
                let mut s = BTreeSet::new(); while s.len() < n { s.insert(1 + (rng.n() % hmax as u64) as i128); }
                let v: Vec<i128> = s.into_iter().collect(); let mx = *v.last().unwrap();
                for x in [2*mx*mx, 2*mx*mx+1, 2*mx*mx + 7, 3*mx*mx+5] {
                    if v.contains(&x) { continue; }
                    let mut w = v.clone(); w.push(x); let (m, _) = ml(&w); let p = psi_max(&v, x); tot_c += 1; if m != p { bad_c += 1; println!("C-FAIL {:?} x={} ML={} psi={}", v, x, show(m), show(p)); }
                }
                for x in 1..=(2*mx) { if v.contains(&x) { continue; } let mut w = v.clone(); w.push(x); let (m,_) = ml(&w); let p = psi_max(&v, x); tot_a += 1; if lt(p, m) { bad_a += 1; println!("A-FAIL {:?} x={} ML={} psi={}", v, x, show(m), show(p)); } }
            }
            println!("law (c): {} cases, {} failures; law (a) ML<=maxPsi: {} cases {} failures", tot_c, bad_c, tot_a, bad_a);
        }
        "pin" => {
            for a in 4..=34i128 {
                let q = 2*a+1; let mut vs: Vec<i128> = (1..a).collect(); vs.push(2*a);
                let (m, arg) = ml(&vs);
                let lam = fr(2, q);
                let okv = m == lam; let tset: BTreeSet<Fr> = arg.iter().cloned().collect();
                let exp: BTreeSet<Fr> = [fr(2,q), fr(q-2,q)].into_iter().collect();
                // (ii): delta = lam - eps, eps = 1/((a+1)q) - tiny choose eps = (1/((a+1)q)) * (1 - 1/100)
                let eps_full = fr(1, (a+1)*q);
                let eps = mul(eps_full, fr(99,100));
                let delta = sub(lam, eps);
                // breakpoints (k±delta)/v
                let mut bps: Vec<Fr> = vec![];
                for &v in &vs { for k in 0..=v { let c = fr(k, v); bps.push(add(c, dv(delta,(v,1)))); bps.push(sub(c, dv(delta,(v,1)))); } }
                bps.push((0,1)); bps.push((1,1));
                bps.retain(|t| le((0,1),*t) && le(*t,(1,1)));
                bps.sort_by(|a,b| (a.0*b.1).cmp(&(b.0*a.1))); bps.dedup();
                let mut pts = bps.clone(); for w in bps.windows(2) { pts.push(fr(w[0].0*w[1].1 + w[1].0*w[0].1, 2*w[0].1*w[1].1)); }
                let mut all_within = true; let mut nfeas = 0; let mut maxdev = (0i128,1i128);
                for t in &pts { let f = f_at(&vs, t.0, t.1); if le(delta, f) { nfeas += 1;
                    // distance to +-2/q mod 1
                    let d1 = { let x = sub(*t, lam); let x = fr(x.0.rem_euclid(x.1), x.1); let y = sub((1,1), x); let (a1,b1) = if lt(x,y) {x} else {y}; fr(a1,b1) };
                    let d2 = { let x = add(*t, lam); let x = fr(x.0.rem_euclid(x.1), x.1); let y = sub((1,1), x); if lt(x,y) {x} else {y} };
                    let dd = if lt(d1,d2) {d1} else {d2}; if lt(maxdev, dd) { maxdev = dd; } if lt(eps, dd) { all_within = false; } } }
                // sharpness at eps_full: local maxima with f >= 1/(a+1) outside the eps_full neighbourhood
                let del2 = fr(1, a+1); let mut outside = 0;
                for (i,&v1) in vs.iter().enumerate() { for &v2 in &vs[i..] { let s = v1+v2; for k in 0..s { let t = fr(k,s); let f = f_at(&vs,t.0,t.1); if le(del2, f) {
                    let d1 = { let x = sub(t, lam); let x = fr(x.0.rem_euclid(x.1), x.1); let y = sub((1,1), x); if lt(x,y) {x} else {y} };
                    let d2 = { let x = add(t, lam); let x = fr(x.0.rem_euclid(x.1), x.1); let y = sub((1,1), x); if lt(x,y) {x} else {y} };
                    let dd = if lt(d1,d2) {d1} else {d2}; if lt(eps_full, dd) { outside += 1; } } } } }
                println!("a={} ML==2/q:{} maximisers=={{+-2/q}}:{} feasible pts@eps*0.99: {} all within eps: {} maxdev/eps={} ; contact pts with f>=1/(a+1) outside eps: {}", a, okv, tset==exp, nfeas, all_within, show(dv(maxdev, eps)), outside);
            }
        }
        "exc" => {
            let mut found = 0;
            for n in 2..=4usize { 
              let hm = 9i128;
              let mut idx: Vec<i128> = (1..=n as i128).collect();
              loop {
                let v = idx.clone(); let mx = *v.last().unwrap();
                for x in 1..(2*mx*mx) { if v.contains(&x) { continue; } let mut w = v.clone(); w.push(x); let (m,_) = ml(&w); let p = psi_max(&v,x);
                    if m != p && found < 25 { found += 1; println!("EXC {:?} x={} ML={} maxPsi={} q*maxV thresholds: 2maxV^2={}", v, x, show(m), show(p), 2*mx*mx); } }
                // next combination
                let mut i = n; let mut done = true; while i > 0 { i -= 1; if idx[i] < hm - (n - 1 - i) as i128 { idx[i] += 1; for j in i+1..n { idx[j] = idx[j-1]+1; } done = false; break; } }
                if done { break; }
              }
            }
        }
        "counts" => {
            for (n, h) in [(2i128,300i128),(3,300),(4,150),(5,75),(6,52),(7,34),(8,24)] {
                let mut tot: i128 = 0; for d in 1..=h { tot += mobius(d) * binom(h / d, n); }
                println!("n={} H={} primitive n-subsets of [1,H]: {}", n, h, tot);
            }
        }
        "window" => {
            // args: n H  -> smallest ML above 1/(n+1) among primitive n-sets in [1,H]
            let n: usize = args[2].parse().unwrap(); let h: i128 = args[3].parse().unwrap();
            let t: Fr = fr(2, 2*(n as i128)+1);
            // threshold for early exit: anything with ML > T is irrelevant (T = 2/(2n+1) or the known smaller value)
            let thr = if args.len() > 4 { let p: Vec<i128> = args[4].split('/').map(|x| x.parse().unwrap()).collect(); fr(p[0], p[1]) } else { t };
            let cfg = Cfg { n, h, thr, primitive_only: true };
            let mut st = Stats::default(); let full: u32 = (2..=n as u32).fold(0, |a, m| a | (1 << m));
            dfs(&cfg, &mut vec![], 1, 0, 0, full, &mut st);
            println!("n={} H={} thr={} : N1-sets {} ; survivors(ML<=thr) {} ; tight {} ; ML<1/(n+1): {} ; min ML above 1/(n+1) = {:?} attained by {} sets, e.g. {:?}", n, h, show(thr), st.n1, st.surv, st.tight, st.below, st.min_above.map(show), st.min_sets.len(), st.min_sets.iter().take(3).collect::<Vec<_>>());
            println!("tight sets: {:?}", st.tight_list);
        }
        "spec" => {
            let n: usize = args[2].parse().unwrap(); let h: i128 = args[3].parse().unwrap();
            let p: Vec<i128> = args[4].split('/').map(|x| x.parse().unwrap()).collect(); let thr = fr(p[0], p[1]);
            let cfg = Cfg { n, h, thr, primitive_only: true };
            let mut st = Stats::default(); let full: u32 = (2..=n as u32).fold(0, |a, m| a | (1 << m));
            dfs(&cfg, &mut vec![], 1, 0, 0, full, &mut st);
            let nn = n as i128;
            let mut fam: std::collections::BTreeMap<String, Vec<i128>> = Default::default();
            for (v, (cnt, ex)) in &st.vals { let (a, b) = (v.0, v.1); // value a/b reduced; classify s/(n s + k): k = b/g... find s,k with a*(n s + k) = b*s*? 
                // v = a/b ; write v = s/(n s + k) with s = a*m, n s + k = b*m for m: k = b*m - n*a*m = m (b - n a); choose m=1 -> s=a,k=b-n a (reduced form)
                let k = b - nn * a; fam.entry(format!("k={}", k)).or_default().push(a); let _ = (cnt, ex); }
            for (k, ss) in &fam { println!("n={} H={}: {} values with reduced form s/(n s+{}): s in {:?}", n, h, ss.len(), &k[2..], ss); }
            println!("N1-sets {} survivors {}", st.n1, st.surv);
        }
        "ak" => {
            for a in 4..=40i128 { let mut vs: Vec<i128> = (1..a).collect(); vs.push(a+1); vs.push(2*a); let (m, _) = ml(&vs); let t = fr(1, a+2);
                println!("a={} A_a+{{a+1}} n={} ML={} 1/(a+2)={} {}", a, vs.len(), show(m), show(t), if m==t {"TIGHT"} else if lt(t,m) {"above"} else {"BELOW"}); }
        }
        "kr" => {
            let mut bad = 0; let mut tot = 0;
            for s in 1..=6i128 { for a in 4..=30i128 { let mut vs: Vec<i128> = (1..a).collect(); vs.push(s*a); let (m, arg) = ml(&vs);
                let q = s*a+1; let lam = fr(s, q); let exp: BTreeSet<Fr> = [fr(s,q), fr(q-s,q)].into_iter().collect(); let got: BTreeSet<Fr> = arg.iter().cloned().collect();
                tot += 1; if m != lam { bad += 1; println!("VALUE FAIL s={} a={} ML={}", s, a, show(m)); } else if got != exp { if s >= 2 { bad += 1; } println!("s={} a={}: maximisers {:?} (expected only +-s/(as+1))", s, a, got.iter().map(|x| show(*x)).collect::<Vec<_>>().into_iter().take(6).collect::<Vec<_>>()); } }
            }
            println!("Kravitz value tests {} ; failures (value, or maximiser set != {{+-}} for s>=2) {}", tot, bad);
        }
        "kill" => {
            let mut rng = Rng(0x9E3779B97F4A7C15); let mut tot = 0u64; let mut bad = 0u64; let mut gt1 = 0u64; let mut maxl = 0i128;
            for _ in 0..200000 {
                let a = 4 + (rng.n() % 40) as i128; let q = 2*a + 1;
                let l = 1 + (rng.n() % 400) as i128; if gcd(l, q) != 1 { continue; }
                let w = 1 + (rng.n() % 3000) as i128; if w % l == 0 { continue; }
                let d = gcd(w, l); let per = l / d;
                // killed set over m in [0, 2*l) to test periodicity
                let killed = |m: i128| -> bool { let y = (w * (2 + q * m)).rem_euclid(q * l); let c = if 2 * y > q * l { y - q * l } else { y }; c.abs() < 2 * l };
                let mut cnt = 0i128; let mut okper = true;
                for m in 0..2*per { let k = killed(m); if m < per { if k { cnt += 1; } } else if k != killed(m - per) { okper = false; } }
                // formula
                let mut f = 0i128; let qd = q * d; let tw = 2 * w; for v in (-2*l+1)..(2*l) { if (v - tw).rem_euclid(qd) == 0 { f += 1; } }
                let bound = (4 * l + q * d - 1) / (q * d);
                tot += 1; if !okper || cnt != f || cnt > bound { bad += 1; println!("FAIL a={} L={} w={} cnt={} formula={} bound={} per={}", a, l, w, cnt, f, bound, okper); }
                if cnt > 1 { gt1 += 1; } if cnt > maxl { maxl = cnt; }
            }
            println!("kill-set tests {} failures {} (cases with >1 class: {}, max classes {})", tot, bad, gt1, maxl);
        }
        "census" => {
            let n: usize = args[2].parse().unwrap(); let h: i128 = args[3].parse().unwrap();
            let cfg = Cfg { n, h, thr: fr(1, n as i128 + 1), primitive_only: false };
            let mut st = Stats::default(); let full: u32 = (2..=n as u32).fold(0, |a, m| a | (1 << m));
            dfs(&cfg, &mut vec![], 1, 0, 0, full, &mut st);
            println!("census n={} H={}: N1-sets {} ; ML<=1/(n+1): {} (tight {}, below {})", n, h, st.n1, st.surv, st.tight, st.below);
            let prim: Vec<_> = st.tight_list.iter().filter(|v| v.iter().fold(0, |g, &x| gcd(g, x)) == 1).collect(); println!("primitive tight listed (<=40 listed): {:?}", prim);
        }
        _ => {}
    }
}
