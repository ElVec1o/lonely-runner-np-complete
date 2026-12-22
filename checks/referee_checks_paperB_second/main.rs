// independent exact spot checks for Paper B. Integer arithmetic, overflow checks on.
use std::env;
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q { n: i128, d: i128 }
fn q(n: i128, d: i128) -> Q { let g = gcd(n, d).max(1); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
impl Q {
    fn lt(&self, o: &Q) -> bool { self.n * o.d < o.n * self.d }
    fn le(&self, o: &Q) -> bool { self.n * o.d <= o.n * self.d }
    fn add(&self, o: &Q) -> Q { q(self.n * o.d + o.n * self.d, self.d * o.d) }
    fn sub(&self, o: &Q) -> Q { q(self.n * o.d - o.n * self.d, self.d * o.d) }
    fn divi(&self, v: i128) -> Q { q(self.n, self.d * v) }
}
// f_V at t = p/d : returns numerator over d
fn fnum(v: &[i128], p: i128, d: i128) -> i128 {
    let mut m = d;
    for &x in v { let r = (p * x).rem_euclid(d); let r = r.min(d - r); if r < m { m = r; } }
    m
}
fn sums(v: &[i128]) -> Vec<i128> {
    let mut s = vec![];
    for i in 0..v.len() { for j in i..v.len() { s.push(v[i] + v[j]); } }
    s.sort(); s.dedup(); s
}
fn ml(v: &[i128]) -> Q {
    let mut best = q(0, 1);
    for s in sums(v) {
        for k in 1..=(s / 2) {
            // early exit
            let mut m = s; let mut ok = true;
            for &x in v { let r = (k * x).rem_euclid(s); let r = r.min(s - r); if r < m { m = r; } if q(m, s).le(&best) { ok = false; break; } }
            if ok { best = q(m, s); }
        }
    }
    best
}
fn ml_ge(v: &[i128], t: &Q) -> bool {
    for s in sums(v) {
        for k in 1..=(s / 2) {
            let mut m = s; let mut ok = true;
            for &x in v { let r = (k * x).rem_euclid(s); let r = r.min(s - r); if r < m { m = r; } if q(m, s).lt(t) { ok = false; break; } }
            if ok { return true; }
        }
    }
    false
}
fn anchor(a: i128) -> Vec<i128> { let mut v: Vec<i128> = (1..a).collect(); v.push(2 * a); v }
// feasible set of f_V >= delta on [0,1] as closed intervals (exact)
fn feasible(v: &[i128], delta: &Q) -> Vec<(Q, Q)> {
    let mut arcs: Vec<(Q, Q)> = vec![];
    for &x in v { for j in 0..=x { let c = q(j, x); let w = delta.divi(x); arcs.push((c.sub(&w), c.add(&w))); } }
    arcs.sort_by(|a, b| if a.0.lt(&b.0) { std::cmp::Ordering::Less } else if b.0.lt(&a.0) { std::cmp::Ordering::Greater } else { std::cmp::Ordering::Equal });
    let mut out = vec![]; let mut reach = q(0, 1); let one = q(1, 1);
    for (l, r) in arcs {
        if reach.le(&l) { let hi = if l.lt(&one) { l } else { one }; if reach.le(&hi) { out.push((reach, hi)); } }
        if reach.lt(&r) { reach = r; }
    }
    if reach.le(&one) { out.push((reach, one)); }
    out
}
fn main() {
    let args: Vec<String> = env::args().collect();
    match args[1].as_str() {
        "anchor" => {
            // Lemma pin: for eps < 1/((a+1)q) the feasible set at lambda-eps lies in +-(2/q +-eps); at eps=1/((a+1)q) it does not; eps=0: exactly +-2/q
            for a in 4..=40i128 {
                let qq = 2 * a + 1; let v = anchor(a);
                let lam = q(2, qq);
                let ok_ml = ml(&v) == lam;
                let chk = |eps: &Q| -> (bool, usize) {
                    let delta = lam.sub(eps);
                    let f = feasible(&v, &delta);
                    let c1 = lam; let c2 = q(1, 1).sub(&lam);
                    let mut inside = true;
                    for (al, be) in &f {
                        let in1 = c1.sub(eps).le(al) && be.le(&c1.add(eps));
                        let in2 = c2.sub(eps).le(al) && be.le(&c2.add(eps));
                        if !(in1 || in2) { inside = false; }
                    }
                    (inside, f.len())
                };
                let crit = q(1, (a + 1) * qq);
                let (i0, n0) = chk(&q(0, 1));
                let (i1, n1) = chk(&q(999, 1000 * (a + 1) * qq));
                let (i2, n2) = chk(&crit);
                // also tiny eps ranges
                let (i3, _) = chk(&q(1, 3 * (a + 1) * qq));
                println!("a={a} ML==2/q:{ok_ml} eps=0:inside={i0},comps={n0} | 0.999crit:inside={i1},comps={n1} | 1/3crit:{i3} | crit:inside={i2},comps={n2}");
            }
        }
        "onefast" => {
            let vv: Vec<i128> = args[2].split(',').map(|x| x.parse().unwrap()).collect();
            let xs: Vec<i128> = args[3].split(',').map(|x| x.parse().unwrap()).collect();
            let nn: i128 = 1_000_000;
            // candidate local maxima
            let mut cands: Vec<(i128, i128)> = vec![];
            for s in sums(&vv) { for k in 1..s { let g = gcd(k, s); let (a, b) = (k / g, s / g); if !cands.contains(&(a, b)) { cands.push((a, b)); } } }
            let mut loc: Vec<(i128, i128, i128)> = vec![]; // (k,s,num of lambda over s)
            for &(k, s) in &cands {
                let f0 = fnum(&vv, k, s);
                if f0 == 0 { continue; }
                let fm = fnum(&vv, k * nn - 1, s * nn); let fp = fnum(&vv, k * nn + 1, s * nn);
                let f0q = q(f0, s);
                if q(fm, s * nn).lt(&f0q) && q(fp, s * nn).lt(&f0q) { loc.push((k, s, f0)); }
            }
            println!("ML({:?}) = {:?}; |Loc|={}", vv, ml(&vv), loc.len());
            for &x in &xs {
                let mut best = q(0, 1); let mut arg = (0, 0);
                for &(k, s, ln) in &loc {
                    let lam = q(ln, s);
                    // w = max v with kv = -lambda mod s
                    let w = vv.iter().filter(|&&v| (k * v).rem_euclid(s) == (s - ln).rem_euclid(s)).max().cloned().unwrap();
                    let r = (k * x).rem_euclid(s); let r = if 2 * r > s { r - s } else { r };
                    let rho = q(r, s);
                    let psi = if rho.n.abs() * lam.d >= lam.n * rho.d { lam } else { q(lam.n * x * rho.d + rho.n * w * lam.d, lam.d * rho.d * (x + w)) };
                    if best.lt(&psi) { best = psi; arg = (k, s); }
                }
                let mut vx = vv.clone(); vx.push(x);
                println!("x={x}: max Psi = {}/{} (at t1={}/{}), ML(V u {{x}}) = {:?}", best.n, best.d, arg.0, arg.1, ml(&vx));
            }
        }
        "window" => {
            for vv in [vec![1i128, 5, 6, 11, 16, 17], vec![1, 2, 3, 4, 5, 7, 18]] {
                let ss = sums(&vv);
                let mut pairs = 0; let mut times: Vec<(i128, i128)> = vec![]; let mut vals: Vec<Q> = vec![];
                for &s in &ss { for k in 1..=(s / 2) { pairs += 1; let g = gcd(k, s); let t = (k / g, s / g); if !times.contains(&t) { times.push(t); let f = q(fnum(&vv, k, s), s); if !vals.contains(&f) { vals.push(f); } } } }
                vals.sort_by(|a, b| if a.lt(b) { std::cmp::Ordering::Greater } else { std::cmp::Ordering::Less });
                let top: Vec<String> = vals.iter().take(7).map(|x| format!("{}/{}", x.n, x.d)).collect();
                println!("V={:?}: distinct sums {}, pairs (k,s) = {}, distinct times = {}, ML={:?}, top values {:?}", vv, ss.len(), pairs, times.len(), ml(&vv), top);
            }
        }
        "spec" => {
            let n: usize = args[2].parse().unwrap(); let h: i128 = args[3].parse().unwrap();
            let mut cur: Vec<i128> = vec![]; let mut stats = (0u64, 0u64, 0u64, 0u64); // sets, tight, below, denviol
            let mut smallest: Option<(Q, Vec<i128>)> = None; let mut tight_sets: Vec<Vec<i128>> = vec![];
            fn rec(n: usize, h: i128, start: i128, g: i128, cur: &mut Vec<i128>, st: &mut (u64, u64, u64, u64), sm: &mut Option<(Q, Vec<i128>)>, ts: &mut Vec<Vec<i128>>) {
                if cur.len() == n {
                    if g != 1 { return; }
                    st.0 += 1;
                    let m = ml(cur); let b = q(1, n as i128 + 1);
                    if m == b { st.1 += 1; ts.push(cur.clone()); }
                    else if m.lt(&b) { st.2 += 1; }
                    else {
                        let mx = *cur.last().unwrap();
                        let need = b.add(&q(1, 2 * (n as i128 + 1) * mx));
                        if m.lt(&need) { st.3 += 1; }
                        match sm { Some((best, _)) if !m.lt(best) => {}, _ => { *sm = Some((m, cur.clone())); } }
                    }
                    return;
                }
                let mut x = start;
                while x <= h { if h - x + 1 < (n - cur.len()) as i128 { break; } cur.push(x); rec(n, h, x + 1, gcd(g, x), cur, st, sm, ts); cur.pop(); x += 1; }
            }
            rec(n, h, 1, 0, &mut cur, &mut stats, &mut smallest, &mut tight_sets);
            let (m, s) = smallest.unwrap();
            println!("n={n} H={h}: primitive sets={}, tight={}, below={}, denominator-lemma violations={}, smallest ML>1/(n+1) = {}/{} (2/(2n+1)={}/{}) e.g. {:?}; tight sets {:?}", stats.0, stats.1, stats.2, stats.3, m.n, m.d, 2, 2 * n + 1, s, tight_sets);
        }
        "crit" => {
            // random pinned instances: criterion + kill classes
            let seed: u64 = args[2].parse().unwrap(); let cnt: usize = args[3].parse().unwrap();
            let mut st = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let mut rnd = move |m: i128| -> i128 { st ^= st << 13; st ^= st >> 7; st ^= st << 17; (st % (m as u64)) as i128 };
            let ls = [6i128, 10, 12, 15, 20, 30, 60, 14, 21];
            let (mut agree, mut yes, mut bad, mut kbad, mut kcount, mut over) = (0, 0, 0, 0, 0, 0);
            let mut done = 0;
            while done < cnt {
                let l = ls[rnd(ls.len() as i128) as usize]; let a = 4 + rnd(11); let qq = 2 * a + 1;
                if gcd(qq, l) != 1 { continue; }
                let mut v: Vec<i128> = anchor(a).iter().map(|x| x * l).collect();
                let nw = 1 + rnd(12); let mut w = vec![];
                for _ in 0..nw { let mut x; loop { x = 1 + rnd(3 * qq * l); if x % l != 0 { if rnd(3) == 0 { x = qq * (1 + rnd(l)); if x % l == 0 { continue; } } if !v.contains(&x) && !w.contains(&x) { break; } } } w.push(x); }
                let mut vv = v.clone(); vv.extend(w.iter().cloned()); vv.sort(); vv.dedup();
                let truth = ml_ge(&vv, &q(2, qq));
                // criterion
                let mut free = false;
                for m in 0..l {
                    let mut killed = false;
                    for &x in &w { let y = (x * (2 + qq * m)).rem_euclid(qq * l); let c = y.min(qq * l - y); if c < 2 * l { killed = true; break; } }
                    if !killed { free = true; break; }
                }
                if free == truth { agree += 1; } else { bad += 1; }
                if truth { yes += 1; }
                // kill classes
                for &x in &w {
                    let d = gcd(x, l); let md = l / d; let mut cls = 0;
                    for m in 0..md { let y = (x * (2 + qq * m)).rem_euclid(qq * l); let c = y.min(qq * l - y); if c < 2 * l { cls += 1; } }
                    // periodic mod l/d: check m and m+md agree
                    for m in 0..md { let k1 = { let y = (x * (2 + qq * m)).rem_euclid(qq * l); y.min(qq * l - y) < 2 * l }; let k2 = { let y = (x * (2 + qq * (m + md))).rem_euclid(qq * l); y.min(qq * l - y) < 2 * l }; if k1 != k2 { kbad += 1; } }
                    let bound = (4 * l + qq * d - 1) / (qq * d);
                    if cls > bound { over += 1; }
                    let formula = if x % qq != 0 { let mut c = 0; for u in (-2 * l + 1)..(2 * l) { if (u - 2 * x).rem_euclid(qq * d) == 0 { c += 1; } } c } else { let wp = x / qq; let dd = gcd(wp, l); let mut c = 0; for u in (-(2 * l) / qq - 1)..=((2 * l) / qq + 1) { if u * qq > -2 * l && u * qq < 2 * l && (u - 2 * wp).rem_euclid(dd) == 0 { c += 1; } } if dd != d { kbad += 1000; } c };
                    kcount += 1; if formula != cls { kbad += 1; }
                }
                done += 1;
            }
            println!("crit: instances {cnt}, criterion agree {agree}, disagree {bad}, yes-instances {yes}; kill speeds checked {kcount}, formula/period mismatches {kbad}, ell>ceil-bound {over}");
        }
        "merge" => {
            // rows (a,b) list from args[2] like "0,2;1,-3;2,-3;4,3"; ML_2 over rational grid N, and max over primitive w with |w|<=B of ML_1(Aw)
            let rows: Vec<(i128, i128)> = args[2].split(';').map(|r| { let z: Vec<i128> = r.split(',').map(|x| x.parse().unwrap()).collect(); (z[0], z[1]) }).collect();
            let nmax: i128 = args[3].parse().unwrap(); let bb: i128 = args[4].parse().unwrap();
            // ML_2: maximum of g over u in (1/N)Z^2, N <= nmax, exact fractions with denominator N*... g(u) = min_k ||a.u|| = min_k min(r,N-r)/N, r=(a1*i+a2*j) mod N
            let mut best = q(0, 1); let mut arg = (0, 0, 1);
            for n in 1..=nmax { for i in 0..n { for j in 0..n {
                let mut m = n; for &(a1, a2) in &rows { let r = (a1 * i + a2 * j).rem_euclid(n); let r = r.min(n - r); if r < m { m = r; } }
                let g = q(m, n); if best.lt(&g) { best = g; arg = (i, j, n); }
            } } }
            println!("ML_2 (grid up to N={nmax}) >= {}/{} at u=({}/{},{}/{})", best.n, best.d, arg.0, arg.2, arg.1, arg.2);
            let mut bw = q(0, 1); let mut warg = (0, 0);
            for w1 in -bb..=bb { for w2 in -bb..=bb { if (w1, w2) == (0, 0) || gcd(w1, w2) != 1 { continue; }
                let mut vals: Vec<i128> = rows.iter().map(|&(a1, a2)| (a1 * w1 + a2 * w2).abs()).collect();
                if vals.iter().any(|&x| x == 0) { continue; }
                vals.sort(); let nd = vals.len(); vals.dedup(); if args.len() > 5 && vals.len() == nd { continue; }
                let m = ml(&vals); if bw.lt(&m) { bw = m; warg = (w1, w2); }
            } }
            println!("max over primitive w with |w_i|<={bb} of ML_1(Aw) = {}/{} at w={:?}", bw.n, bw.d, warg);
        }
        _ => {}
    }
}
