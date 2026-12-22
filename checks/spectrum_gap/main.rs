// spectrum tools. Exact integer arithmetic only (i64/i128, overflow-checks on in release).
// Subcommands:
//   selftest                 controls (must pass) and must-fail controls (must be detected)
//   mlwin n H                all n-sets of distinct speeds in [1,H] with gcd 1; ML values in [1/(n+1),1/n)
//   s2t4 h H3                D(U) for 2-dim subtori U of T^4 with generator rows in [-h,h]^2,
//                            compared with S_1(T^3) computed from speed sets in [1,H3]
//   merge n h trials seed    checks the merging lemma on random j=2 subtori of T^n
use std::collections::{BTreeMap, HashSet};

fn gcd(a: i64, b: i64) -> i64 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }

/// exact ML as reduced (num, den); candidates t = k/L, L in {v_i+v_j : i<=j}, every k (ml_standard rule).
/// If cut = Some(c): returns None as soon as ML >= 1/c is certified.
fn ml(v: &[i64], cut: Option<i64>) -> Option<(i64, i64)> {
    let mut ls: Vec<i64> = Vec::new();
    for i in 0..v.len() { for j in i..v.len() { ls.push(v[i] + v[j]); } }
    ls.sort(); ls.dedup();
    let (mut bn, mut bd) = (0i64, 1i64);
    for &l in &ls {
        for k in 0..l {
            let mut m = i64::MAX;
            for &a in v { let r = (a * k) % l; let d = if r < l - r { r } else { l - r }; if d < m { m = d; if m * bd <= bn * l { break; } } }
            if m * bd > bn * l { bn = m; bd = l; if let Some(c) = cut { if bn * c >= bd { return None; } } }
        }
    }
    let g = gcd(bn, bd); Some((bn / g, bd / g))
}

fn cmp_frac(a: (i64, i64), b: (i64, i64)) -> std::cmp::Ordering { ((a.0 as i128) * (b.1 as i128)).cmp(&((b.0 as i128) * (a.1 as i128))) }
fn red(a: (i64, i64)) -> (i64, i64) { let g = gcd(a.0, a.1); let s = if a.1 < 0 { -1 } else { 1 }; (s * a.0 / g, s * a.1 / g) }

fn mlwin(n: usize, h: i64) {
    let mut map: BTreeMap<(i64, i64), (u64, Vec<i64>)> = BTreeMap::new();
    let mut cur: Vec<i64> = Vec::with_capacity(n);
    let mut total = 0u64;
    fn rec(n: usize, h: i64, start: i64, cur: &mut Vec<i64>, map: &mut BTreeMap<(i64, i64), (u64, Vec<i64>)>, total: &mut u64) {
        if cur.len() == n {
            let g = cur.iter().fold(0, |g, &x| gcd(g, x)); if g != 1 { return; }
            *total += 1;
            if let Some(r) = ml(cur, Some(n as i64)) {
                let e = map.entry(r).or_insert((0, cur.clone())); e.0 += 1;
            }
            return;
        }
        let need = (n - cur.len()) as i64;
        let mut s = start; while s + need - 1 <= h { cur.push(s); rec(n, h, s + 1, cur, map, total); cur.pop(); s += 1; }
    }
    rec(n, h, 1, &mut cur, &mut map, &mut total);
    println!("# mlwin n={} H={} sets_gcd1={} values_below_1/n={}", n, h, total, map.len());
    println!("# ML  x=1/(1/n-ML)  count  first_witness   (x is the reciprocal of the D-offset above d0=1/2-1/n)");
    let nn = n as i64;
    for (r, (c, w)) in map.iter() {
        // 1/n - p/q = (q - n p)/(n q)
        let x = red((nn * r.1, r.1 - nn * r.0));
        let below = if cmp_frac(*r, (1, nn + 1)) == std::cmp::Ordering::Less { " BELOW_1/(n+1)!" } else { "" };
        println!("{}/{}\t{}/{}\t{}\t{:?}{}", r.0, r.1, x.0, x.1, c, w, below);
    }
}

// ---------- 2-dim subtori of T^n given by rows a_k in Z^2 ----------
/// D(U) for U = pi(A R^2), rows a_k (nonzero). Exact: min of f over all arrangement vertices.
fn d_of_u(rows: &[(i64, i64)]) -> (i64, i64) {
    let mut rs: Vec<(i64, i64)> = Vec::new();
    let mut push = |x: (i64, i64), rs: &mut Vec<(i64, i64)>| { if x != (0, 0) { let y = if x.0 < 0 || (x.0 == 0 && x.1 < 0) { (-x.0, -x.1) } else { x }; if !rs.contains(&y) { rs.push(y); } } };
    for (k, a) in rows.iter().enumerate() {
        push((2 * a.0, 2 * a.1), &mut rs);
        for b in rows.iter().skip(k + 1) { push((a.0 + b.0, a.1 + b.1), &mut rs); push((a.0 - b.0, a.1 - b.1), &mut rs); }
    }
    let mut best = (1i64, 2i64);
    for i in 0..rs.len() { for j in i + 1..rs.len() {
        let (r, s) = (rs[i], rs[j]);
        let det = (r.0 * s.1 - r.1 * s.0).abs(); if det == 0 { continue; }
        for p1 in 0..det { for p2 in 0..det {
            if (r.0 * p1 + r.1 * p2) % det != 0 || (s.0 * p1 + s.1 * p2) % det != 0 { continue; }
            // f = max_k |(2 a.p mod 2det) - det| / (2 det)
            let mut mx = 0i64;
            for a in rows { let t = (2 * (a.0 * p1 + a.1 * p2)).rem_euclid(2 * det); let d = (t - det).abs(); if d > mx { mx = d; } }
            let val = (mx, 2 * det);
            if cmp_frac(val, best) == std::cmp::Ordering::Less { best = val; }
        }}
    }}
    red(best)
}

/// value of f at y = p/q (independent evaluation, used for controls)
fn f_at(rows: &[(i64, i64)], p: (i64, i64), q: i64) -> (i64, i64) {
    let mut mx = 0i64;
    for a in rows { let t = (2 * (a.0 * p.0 + a.1 * p.1)).rem_euclid(2 * q); let d = (t - q).abs(); if d > mx { mx = d; } }
    red((mx, 2 * q))
}

/// The merging line of the angular argument: sign-normalise rows into a half-plane, take the rows of
/// extreme angle a,b, u = perp(a-b). Returns u and the speed vector (a_k . u).
fn merge_line(rows: &[(i64, i64)]) -> Option<((i64, i64), Vec<i64>)> {
    // generic functional phi(x)=x.0*BIG + x.1 with BIG large: phi>0 open half plane containing all sign-normalised rows
    let big = 1_000_003i64;
    let norm: Vec<(i64, i64)> = rows.iter().map(|&a| if a.0 * big + a.1 < 0 { (-a.0, -a.1) } else { a }).collect();
    // angle order inside the half plane phi>0: compare by cross product sign (all in an open half plane => total preorder)
    let mut lo = norm[0]; let mut hi = norm[0];
    for &a in &norm { if lo.0 * a.1 - lo.1 * a.0 < 0 { lo = a; } if hi.0 * a.1 - hi.1 * a.0 > 0 { hi = a; } }
    let d = (hi.0 - lo.0, hi.1 - lo.1); if d == (0, 0) { return None; }
    let g = gcd(d.0, d.1); let u = (-d.1 / g, d.0 / g);
    let sp: Vec<i64> = rows.iter().map(|a| a.0 * u.0 + a.1 * u.1).collect();
    Some((u, sp))
}

fn d_line(speeds: &[i64]) -> Option<(i64, i64)> {
    if speeds.iter().any(|&x| x == 0) { return None; }
    let mut v: Vec<i64> = speeds.iter().map(|x| x.abs()).collect(); v.sort(); v.dedup();
    let g = v.iter().fold(0, |g, &x| gcd(g, x)); let v: Vec<i64> = v.iter().map(|x| x / g).collect();
    let m = ml(&v, None).unwrap(); Some(red((m.1 - 2 * m.0, 2 * m.1)))
}

fn s1_t3(h3: i64) -> HashSet<(i64, i64)> {
    let mut s = HashSet::new();
    for a in 1..=h3 { for b in a..=h3 { for c in b..=h3 {
        if gcd(gcd(a, b), c) != 1 { continue; }
        let mut v = vec![a, b, c]; v.dedup();
        let m = ml(&v, None).unwrap(); s.insert(red((m.1 - 2 * m.0, 2 * m.1)));
    }}}
    s
}

fn s2t4(h: i64, h3: i64) {
    let mut vecs = Vec::new();
    for x in -h..=h { for y in -h..=h { if (x, y) == (0, 0) { continue; } if x < 0 || (x == 0 && y < 0) { continue; } if gcd(x, y) > 0 { vecs.push((x, y)); } } }
    let nv = vecs.len();
    let mut vals: BTreeMap<(i64, i64), (u64, Vec<(i64, i64)>)> = BTreeMap::new();
    let mut nu = 0u64; let mut merge_fail = 0u64; let mut merge_above = 0u64;
    for i in 0..nv { for j in i..nv { for k in j..nv { for l in k..nv {
        let rows = [vecs[i], vecs[j], vecs[k], vecs[l]];
        let rank2 = rows.iter().any(|a| rows.iter().any(|b| a.0 * b.1 - a.1 * b.0 != 0)); if !rank2 { continue; }
        nu += 1;
        let d = d_of_u(&rows);
        // merging-lemma control: the merged line is proper, has <=3 distinct |speeds|, and D(line) >= D(U), D(line) <= 1/4
        match merge_line(&rows) {
            None => merge_fail += 1,
            Some((_u, sp)) => match d_line(&sp) {
                None => merge_fail += 1,
                Some(dl) => {
                    let mut ab: Vec<i64> = sp.iter().map(|x| x.abs()).collect(); ab.sort(); ab.dedup();
                    if ab.len() > 3 { merge_fail += 1; }
                    if cmp_frac(dl, d) == std::cmp::Ordering::Less { println!("ERROR line below D(U) {:?}", rows); }
                    if cmp_frac(dl, (1, 4)) == std::cmp::Ordering::Greater { merge_above += 1; }
                }
            },
        }
        let e = vals.entry(d).or_insert((0, rows.to_vec())); e.0 += 1;
    }}}}
    let s3 = s1_t3(h3);
    println!("# s2t4 h={} H3={} subtori(row-multisets)={} distinct D(U)={} merge_fail={} merge_line_above_1/4={} |S1(T3) found|={}", h, h3, nu, vals.len(), merge_fail, merge_above, s3.len());
    println!("# D(U)\tcount\tin_S1(T^3)[H3]\tfirst_rows");
    let mut notin = 0;
    for (d, (c, w)) in vals.iter() { let inn = s3.contains(d); if !inn { notin += 1; } println!("{}/{}\t{}\t{}\t{:?}", d.0, d.1, c, if inn { "yes" } else { "NO" }, w); }
    println!("# values not found in S1(T^3) up to H3: {}", notin);
}

struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn range(&mut self, lo: i64, hi: i64) -> i64 { lo + (self.next() % ((hi - lo + 1) as u64)) as i64 } }

fn merge_check(n: usize, h: i64, trials: u64, seed: u64) {
    // random rows in [-h,h]^2, rank 2; verify merge line is proper with <= n-1 distinct |speeds|
    let mut rng = Rng(seed | 1); let mut bad = 0u64; let mut done = 0u64;
    while done < trials {
        let rows: Vec<(i64, i64)> = (0..n).map(|_| loop { let a = (rng.range(-h, h), rng.range(-h, h)); if a != (0, 0) { break a; } }).collect();
        if !rows.iter().any(|a| rows.iter().any(|b| a.0 * b.1 - a.1 * b.0 != 0)) { continue; }
        done += 1;
        match merge_line(&rows) { None => bad += 1, Some((_, sp)) => {
            let mut ab: Vec<i64> = sp.iter().map(|x| x.abs()).collect(); ab.sort(); ab.dedup();
            if sp.iter().any(|&x| x == 0) || ab.len() > n - 1 { bad += 1; println!("MERGE FAIL {:?} -> {:?}", rows, sp); }
        }}
    }
    println!("merge_check n={} h={} trials={} failures={}", n, h, trials, bad);
}

fn selftest() -> bool {
    let mut ok = true;
    let controls: Vec<(Vec<i64>, (i64, i64))> = vec![(vec![1,2,3,4,5],(1,6)),(vec![1,3,4,7],(1,5)),(vec![7,19],(1,2)),(vec![3,4,7,11],(2,9)),
        (vec![1,4,6,7,10,11,12,13,16,17,19,23],(1,9)),(vec![1,5,6,11,16,17],(5,33)),(vec![1,2,3,4,5,7,12],(1,8)),(vec![2,3,6],(1,3)),(vec![5],(1,2)),
        (vec![1,2,3,8],(2,9)),(vec![1,2,6],(2,7)),(vec![1,2,3,12],(3,13))];
    for (v, e) in &controls { let r = ml(v, None).unwrap(); let g = ok_print(&format!("ML{:?}", v), r == *e); println!("   got {}/{} expected {}/{}", r.0, r.1, e.0, e.1); ok &= g; }
    // Kravitz family s/(ns+1) for n=3..6, s=1..6
    for n in 3..=6i64 { for s in 1..=6i64 { let mut v: Vec<i64> = (1..n).collect(); v.push(n * s); let r = ml(&v, None).unwrap(); ok &= ok_print(&format!("Kravitz n={} s={}", n, s), r == red((s, n * s + 1))); } }
    // must-fail control 1: truncating the candidate set to L = v_i + v_j with i<j (dropping 2v_i) must break [5]
    let trunc = { let v = [5i64]; let mut best = (0i64, 1i64); for i in 0..1 { for j in i+1..1 { let l = v[i]+v[j]; for k in 0..l { let r=(v[0]*k)%l; let d=r.min(l-r); if cmp_frac((d,l),best)==std::cmp::Ordering::Greater {best=(d,l);} } } } best };
    ok &= ok_print("must-fail: truncated candidates give wrong ML([5])", trunc != (1, 2));
    // D(U) controls: U = T^2 embedded as rows (1,0),(0,1),(1,0),(0,1) -> D(T^2)=0; rows (1,0),(0,1),(1,1),(1,-1):
    let d0 = d_of_u(&[(1,0),(0,1),(1,0),(0,1)]); ok &= ok_print("D(T^2 in T^4)=0", d0 == (0,1));
    // U = {(x,2x,y,?)}: rows (1,0),(2,0),(0,1),(0,1): D = max(D(<1,2>),0) = 1/2-1/3 = 1/6
    let d1 = d_of_u(&[(1,0),(2,0),(0,1),(0,1)]); ok &= ok_print("D(<1,2> x T)=1/6", d1 == (1,6));
    let d2 = d_of_u(&[(1,0),(2,0),(3,0),(0,1)]); ok &= ok_print("D(<1,2,3> x T)=1/4", d2 == (1,4));
    let d3 = d_of_u(&[(1,0),(2,0),(6,0),(0,1)]); ok &= ok_print("D(<1,2,6> x T)=1/2-2/7=3/14", d3 == (3,14));
    // must-fail control 2: dropping the equality lines (a_k +- a_l) from the vertex set must overestimate some D(U)
    // (checked by evaluating f only on kink vertices for rows (1,0),(2,1),(1,3),(3,2))
    let rows = [(1i64,0i64),(2,1),(1,3),(3,2)];
    let full = d_of_u(&rows);
    let mut kink_only = (1i64,2i64);
    let rk: Vec<(i64,i64)> = rows.iter().map(|a| (2*a.0,2*a.1)).collect();
    for i in 0..rk.len() { for j in i+1..rk.len() { let (r,s)=(rk[i],rk[j]); let det=(r.0*s.1-r.1*s.0).abs(); if det==0 {continue;} for p1 in 0..det { for p2 in 0..det { if (r.0*p1+r.1*p2)%det!=0 || (s.0*p1+s.1*p2)%det!=0 {continue;} let v=f_at(&rows,(p1,p2),det); if cmp_frac(v,kink_only)==std::cmp::Ordering::Less {kink_only=v;} }}}}
    println!("   full D={}/{} kink-only={}/{}", full.0, full.1, kink_only.0, kink_only.1);
    ok &= ok_print("must-fail: kink-only vertex set gives a wrong D(U)", full != kink_only);
    // grid lower-bound control: f at all points p/q, q<=60, is >= D(U) for 200 random U, and equals D(U) for some q when det small
    let mut rng = Rng(20261223); let mut viol = 0; let mut hit = 0;
    for _ in 0..200 {
        let rows: Vec<(i64,i64)> = (0..4).map(|_| loop { let a=(rng.range(-3,3),rng.range(-3,3)); if a!=(0,0) {break a;} }).collect();
        if !rows.iter().any(|a| rows.iter().any(|b| a.0*b.1-a.1*b.0!=0)) { continue; }
        let d = d_of_u(&rows); let mut gm = (1i64,2i64);
        for q in 1..=150i64 { for p1 in 0..q { for p2 in 0..q { let v=f_at(&rows,(p1,p2),q); if cmp_frac(v,gm)==std::cmp::Ordering::Less {gm=v;} }}}
        if cmp_frac(gm,d)==std::cmp::Ordering::Less { viol+=1; println!("   GRID BELOW D(U)! {:?} grid={:?} d={:?}", rows, gm, d); }
        if gm==d { hit+=1; }
    }
    ok &= ok_print(&format!("grid(q<=150) never below D(U) (hits equal: {})", hit), viol==0);
    ok
}
fn ok_print(name: &str, good: bool) -> bool { println!("{} {}", if good { "OK  " } else { "FAIL" }, name); good }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("selftest") => { let g = selftest(); println!("{}", if g { "SELFTEST PASS" } else { "SELFTEST FAIL" }); std::process::exit(if g {0} else {1}); }
        Some("mlwin") => mlwin(a[2].parse().unwrap(), a[3].parse().unwrap()),
        Some("s2t4") => s2t4(a[2].parse().unwrap(), a[3].parse().unwrap()),
        Some("merge") => merge_check(a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap()),
        Some("gapfam") => { // n-sets {1..n-3} + {a<b<c} in [n-2,B]; list ML in (1/(n+1), 2/(2n+1)) and the minimum
            let n: i64 = a[2].parse().unwrap(); let bb: i64 = a[3].parse().unwrap();
            let mut best: Option<((i64,i64),Vec<i64>)> = None; let mut cnt=0u64; let mut seen = BTreeMap::new();
            for x in (n-2)..=bb { for y in x+1..=bb { for z in y+1..=bb {
                let mut v: Vec<i64> = (1..=n-3).collect(); v.push(x); v.push(y); v.push(z);
                if let Some(r) = ml(&v, Some(n)) { if cmp_frac(r,(1,n+1))==std::cmp::Ordering::Greater && cmp_frac(r,(2,2*n+1))==std::cmp::Ordering::Less {
                    cnt+=1; seen.entry(r).or_insert(v.clone());
                    if best.as_ref().map_or(true, |b| cmp_frac(r,b.0)==std::cmp::Ordering::Less) { best=Some((r,v)); } } }
            }}}
            println!("gapfam n={} B={} hits={} distinct={}", n, bb, cnt, seen.len());
            for (r,v) in seen.iter() { println!("  {}/{}  {:?}", r.0, r.1, v); }
            if let Some((r,v))=best { println!("  MIN {}/{} {:?}  (1/(n+1)={}/{})", r.0,r.1,v,1,n+1); }
        }
        Some("ml") => { let v: Vec<i64> = a[2].split(',').map(|x| x.parse().unwrap()).collect(); let r = ml(&v, None).unwrap(); println!("ML{:?}={}/{}", v, r.0, r.1); }
        Some("du") => { let v: Vec<i64> = a[2].split(',').map(|x| x.parse().unwrap()).collect(); let rows: Vec<(i64,i64)> = v.chunks(2).map(|c| (c[0],c[1])).collect(); let d=d_of_u(&rows); println!("D(U)={}/{}", d.0, d.1); }
        _ => eprintln!("usage: spec selftest|mlwin n H|s2t4 h H3|merge n h trials seed|ml v|du rows"),
    }
}
