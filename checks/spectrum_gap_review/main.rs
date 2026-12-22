// independent exact decider. i64 with overflow checks ON (compile with -C overflow-checks=on); cross products in i128.
use std::cmp::Ordering;
use std::env;

fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
type Fr = (i64, i64); // num, den>0
fn red(f: Fr) -> Fr { let g = gcd(f.0, f.1).max(1); (f.0 / g, f.1 / g) }
fn cmp(a: Fr, b: Fr) -> Ordering { ((a.0 as i128) * (b.1 as i128)).cmp(&((b.0 as i128) * (a.1 as i128))) }
fn fs(f: Fr) -> String { let r = red(f); format!("{}/{}", r.0, r.1) }

// distance numerator of (x mod q) to nearest integer, over q
fn dn(x: i64, q: i64) -> i64 { let r = x.rem_euclid(q); r.min(q - r) }

// Decider 1: max over candidate times t=k/(vi+vj), k in [0,q/2]. drop_diag = deliberately broken control.
fn ml1(v: &[i64], drop_diag: bool) -> Fr {
    let mut qs: Vec<i64> = vec![];
    for i in 0..v.len() { for j in i..v.len() { if drop_diag && i == j { continue; } qs.push(v[i] + v[j]); } }
    qs.sort(); qs.dedup();
    let mut best: Fr = (0, 1);
    for &q in &qs {
        for k in 1..=(q / 2) {
            let mut m = i64::MAX;
            let mut ok = true;
            for &x in v {
                let d = dn(x * k, q);
                if (d as i128) * (best.1 as i128) <= (best.0 as i128) * (q as i128) { ok = false; break; }
                if d < m { m = d; }
            }
            if ok { best = (m, q); }
        }
    }
    red(best)
}
// all maximising t in [0,1/2] (reduced) for the given value
fn argmax_ts(v: &[i64], val: Fr) -> Vec<Fr> {
    let mut ts = vec![];
    let mut qs: Vec<i64> = vec![];
    for i in 0..v.len() { for j in i..v.len() { qs.push(v[i] + v[j]); } }
    qs.sort(); qs.dedup();
    for &q in &qs { for k in 1..=(q / 2) {
        let m = v.iter().map(|&x| dn(x * k, q)).min().unwrap();
        if cmp((m, q), val) == Ordering::Equal { ts.push(red((k, q))); }
    } }
    ts.sort_by(|a, b| cmp(*a, *b)); ts.dedup(); ts
}
// Decider 2: feasibility of "exists t with all ||v t|| >= delta", delta=p/r, via left endpoints t=(k+delta)/v_i. Returns feasible points in [0,1).
fn feas_points(v: &[i64], d: Fr) -> Vec<Fr> {
    let (p, r) = d; let mut pts = vec![];
    for &vi in v { for k in 0..vi {
        let n = k * r + p; let den = r * vi;
        if v.iter().all(|&x| (dn(x * n, den) as i128) * (r as i128) >= (p as i128) * (den as i128)) { pts.push(red((n, den))); }
    } }
    pts.sort_by(|a, b| cmp(*a, *b)); pts.dedup(); pts
}
fn ml2_check(v: &[i64], m: Fr) -> bool {
    let mx = *v.iter().max().unwrap();
    let eps: Fr = (1, 8 * mx * mx);
    let up: Fr = red((m.0 * eps.1 + eps.0 * m.1, m.1 * eps.1));
    !feas_points(v, m).is_empty() && feas_points(v, up).is_empty()
}

struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } }

fn parse(s: &str) -> Vec<i64> { s.split(',').map(|x| x.trim().parse().unwrap()).collect() }

fn cmd_ml(v: Vec<i64>) {
    let n = v.len() as i64;
    let m = ml1(&v, false);
    println!("V = {:?}  n={}", v, n);
    println!("ML (decider 1, all candidates t=k/(vi+vj)) = {}", fs(m));
    println!("decider 2 (feasible at ML, infeasible at ML+1/(8 maxV^2)): {}", ml2_check(&v, m));
    println!("1/(n+1) = 1/{}; ML - 1/(n+1) = {}", n + 1, fs((m.0 * (n + 1) - m.1, m.1 * (n + 1))));
    let ts = argmax_ts(&v, m);
    println!("maximising t in [0,1/2]: {:?}", ts.iter().map(|&t| fs(t)).collect::<Vec<_>>());
    for &t in &ts {
        print!("  t={}: ||t v_i|| =", fs(t));
        for &x in &v { print!(" {}", fs((dn(x * t.0, t.1), t.1))); }
        println!();
        print!("     {{t v_i}} numerators/{} =", t.1);
        for &x in &v { print!(" {}", (x * t.0).rem_euclid(t.1)); }
        println!();
    }
    let pts = feas_points(&v, m);
    println!("feasible set at delta=ML, points in [0,1): {:?}", pts.iter().map(|&t| fs(t)).collect::<Vec<_>>());
    // distinct local-max candidate values, descending (top 6)
    let mut qs: Vec<i64> = vec![];
    for i in 0..v.len() { for j in i..v.len() { qs.push(v[i] + v[j]); } }
    qs.sort(); qs.dedup();
    let mut vals: Vec<(Fr, Fr)> = vec![];
    let mut ncand = 0usize;
    for &q in &qs { for k in 1..=(q / 2) { ncand += 1;
        let mm = v.iter().map(|&x| dn(x * k, q)).min().unwrap(); vals.push((red((mm, q)), red((k, q)))); } }
    vals.sort_by(|a, b| cmp(b.0, a.0));
    println!("candidate (q,k) pairs examined: {} (q in {:?})", ncand, qs);
    let mut shown = 0; let mut last: Option<Fr> = None;
    for (val, t) in &vals { if last.map_or(true, |l| cmp(l, *val) != Ordering::Equal) { println!("  value {} at t={}", fs(*val), fs(*t)); shown += 1; last = Some(*val); if shown >= 6 { break; } } }
    let above = vals.iter().filter(|x| cmp(x.0, m) == Ordering::Greater).count();
    println!("candidates with value > ML: {} (must be 0)", above);
}

fn selftest() {
    let mut fails = 0;
    let mut chk = |name: String, got: Fr, want: Fr, v: &[i64]| {
        let ok = cmp(got, want) == Ordering::Equal && ml2_check(v, got);
        if !ok { println!("FAIL {} got {} want {}", name, fs(got), fs(want)); fails += 1; }
    };
    // Kravitz ML(1..n-1, n s) = s/(ns+1), n=2..9, s=1..8
    for n in 2..=9i64 { for s in 1..=8i64 {
        let mut v: Vec<i64> = (1..n).collect(); v.push(n * s);
        chk(format!("Kravitz n={} s={}", n, s), ml1(&v, false), (s, n * s + 1), &v);
    } }
    // [1..n] = 1/(n+1)
    for n in 1..=12i64 { let v: Vec<i64> = (1..=n).collect(); chk(format!("[1..{}]", n), ml1(&v, false), (1, n + 1), &v); }
    // known tight sets (ML = 1/(n+1)) : {1,2,3}, {1,3,4,...}? use {2,3,4,5,...}? check fixed list
    let tight: Vec<Vec<i64>> = vec![vec![1,2,3], vec![1,2,3,4], vec![1,2,3,4,5], vec![1,2,3,4,5,6], vec![1,2,3,4,5,6,7], vec![1,2,3,4,5,6,7,8]];
    for v in &tight { let n = v.len() as i64; chk(format!("tight {:?}", v), ml1(v, false), (1, n + 1), v); }
    // misc known values
    chk("{1,2,3,8}".into(), ml1(&[1,2,3,8], false), (2, 9), &[1,2,3,8]);
    chk("{1,2,6}".into(), ml1(&[1,2,6], false), (2, 7), &[1,2,6]);
    chk("{1,4}".into(), ml1(&[1,4], false), (2, 5), &[1,4]);
    chk("{5}".into(), ml1(&[5], false), (1, 2), &[5]);
    chk("{1,2}".into(), ml1(&[1,2], false), (1, 3), &[1,2]);
    chk("{1,7,8,15}".into(), ml1(&[1,7,8,15], false), (5, 22), &[1,7,8,15]);
    // random cross-check of the two deciders
    let mut rng = Rng(88172645463325252);
    let mut bad = 0; let trials = 4000;
    for _ in 0..trials {
        let n = 2 + (rng.next() % 7) as usize; let h = 3 + (rng.next() % 60) as i64;
        let mut v: Vec<i64> = vec![]; while v.len() < n.min(h as usize) { let x = 1 + (rng.next() % h as u64) as i64; if !v.contains(&x) { v.push(x); } }
        let m = ml1(&v, false);
        if !ml2_check(&v, m) { bad += 1; }
        // third check: dense brute force on t = k/N, N=lcm-free big grid never exceeds ML
        let nn = 2520i64 * 7; let mut mx: Fr = (0, 1);
        for k in 0..=(nn / 2) { let mm = v.iter().map(|&x| dn(x * k, nn)).min().unwrap(); if cmp((mm, nn), mx) == Ordering::Greater { mx = (mm, nn); } }
        if cmp(mx, m) == Ordering::Greater { bad += 1; println!("grid exceeds decider! {:?}", v); }
    }
    println!("random cross-check of decider1 vs decider2 and grid: {} problems in {} trials", bad, trials);
    if bad > 0 { fails += 1; }
    // must-fail controls
    let broken = ml1(&[5], true); println!("CONTROL drop-diagonal on {{5}}: got {} (true 1/2) -> {}", fs(broken), if cmp(broken,(1,2))!=Ordering::Equal {"detected wrong (good)"} else {"NOT detected (bad)"});
    if cmp(broken,(1,2))==Ordering::Equal { fails += 1; }
    let wrongset = ml1(&[1,2,3,4], false); // true 1/5, must not equal 1/4
    println!("CONTROL {{1,2,3,4}} != 1/4: {}", if cmp(wrongset,(1,4))!=Ordering::Equal {"ok"} else {"BAD"});
    if cmp(wrongset,(1,4))==Ordering::Equal { fails += 1; }
    println!("{}", if fails == 0 { "SELFTEST PASS" } else { "SELFTEST FAIL" });
}

// window enumeration
struct Win { n: usize, hmax: i64, total: u64, below: u64, equal: u64, ge_1n: u64, vals: Vec<(Fr, u64, Vec<i64>)>, minabove: Option<(Fr, Vec<i64>)>, below_w: Vec<Vec<i64>>, den_viol: u64, den_pair_viol: u64, den_checked: u64 , above_min_count: u64}
fn rec(w: &mut Win, cur: &mut Vec<i64>, start: i64, g: i64) {
    if cur.len() == w.n {
        if g != 1 { return; }
        w.total += 1;
        let n = w.n as i64;
        let m = ml1(cur, false);
        let lo: Fr = (1, n + 1); let hi: Fr = (1, n);
        match cmp(m, lo) {
            Ordering::Less => { w.below += 1; if w.below_w.len() < 5 { w.below_w.push(cur.clone()); } return; }
            Ordering::Equal => { w.equal += 1; return; }
            _ => {}
        }
        // m > 1/(n+1): denominator lemma checks
        w.den_checked += 1;
        let mx = *cur.iter().max().unwrap();
        // (num(n+1)-den)*2*maxV >= den
        if ((m.0 * (n + 1) - m.1) as i128) * 2 * (mx as i128) < m.1 as i128 { w.den_viol += 1; }
        let mut okpair = false;
        for i in 0..cur.len() { for j in i..cur.len() { let q = cur[i] + cur[j];
            if (q * m.0) % m.1 == 0 { // ML = b/q with b=q*m.0/m.1; need ML-1/(n+1) >= 1/((n+1)q)
                let b = q * m.0 / m.1; if b * (n + 1) - q >= 1 { okpair = true; } } } }
        if !okpair { w.den_pair_viol += 1; }
        if w.minabove.as_ref().map_or(true, |(f, _)| cmp(m, *f) == Ordering::Less) { w.minabove = Some((m, cur.clone())); }
        if cmp(m, hi) != Ordering::Less { w.ge_1n += 1; return; }
        if let Some(e) = w.vals.iter_mut().find(|e| cmp(e.0, m) == Ordering::Equal) { e.1 += 1; } else { w.vals.push((m, 1, cur.clone())); }
        return;
    }
    let left = (w.n - cur.len()) as i64;
    let mut x = start;
    while x + left - 1 <= w.hmax {
        cur.push(x); rec(w, cur, x + 1, gcd(g, x)); cur.pop(); x += 1;
    }
}
fn cmd_win(n: usize, h: i64) {
    let mut w = Win { n, hmax: h, total: 0, below: 0, equal: 0, ge_1n: 0, vals: vec![], minabove: None, below_w: vec![], den_viol: 0, den_pair_viol: 0, den_checked: 0, above_min_count: 0 };
    let mut cur = vec![]; rec(&mut w, &mut cur, 1, 0);
    println!("WINDOW n={} H={}: primitive n-sets examined: {}", n, h, w.total);
    println!("  ML < 1/(n+1) (would violate LRC): {}  {:?}", w.below, w.below_w);
    println!("  ML == 1/(n+1) (tight): {}", w.equal);
    println!("  ML >= 1/n: {}", w.ge_1n);
    w.vals.sort_by(|a, b| cmp(a.0, b.0));
    println!("  distinct ML values in (1/(n+1), 1/n): {}", w.vals.len());
    for (f, c, wit) in &w.vals { println!("    {}  count={}  first witness {:?}", fs(*f), c, wit); }
    if let Some((f, wit)) = &w.minabove { println!("  smallest ML above 1/(n+1): {} at {:?}; 2/(2n+1) = {}", fs(*f), wit, fs((2, 2 * n as i64 + 1))); }
    println!("  denominator lemma: sets with ML>1/(n+1) checked {}; violations of ML-1/(n+1)>=1/(2(n+1)maxV): {}; sets with no pair (i<=j) giving integrality+gap: {}", w.den_checked, w.den_viol, w.den_pair_viol);
}

// ---- merging lemma tests ----
fn rank(rows: &[Vec<i64>], j: usize) -> usize {
    let mut a: Vec<Vec<i128>> = rows.iter().map(|r| r.iter().map(|&x| x as i128).collect()).collect();
    let mut rk = 0;
    for c in 0..j {
        let mut piv = None; for r in rk..a.len() { if a[r][c] != 0 { piv = Some(r); break; } }
        if let Some(p) = piv { a.swap(rk, p);
            for r in 0..a.len() { if r != rk && a[r][c] != 0 { let (f, g) = (a[rk][c], a[r][c]);
                for cc in 0..j { a[r][cc] = a[r][cc] * f - a[rk][cc] * g; } } }
            rk += 1; }
    }
    rk
}
fn ok_u(rows: &[Vec<i64>], u: &[i64], maxd: usize) -> bool {
    let mut vals: Vec<i64> = vec![];
    for r in rows { let s: i64 = r.iter().zip(u).map(|(a, b)| a * b).sum(); if s == 0 { return false; } vals.push(s.abs()); }
    vals.sort(); vals.dedup(); vals.len() <= maxd
}
fn find_u(rows: &[Vec<i64>], j: usize, rmax: i64, maxd: usize) -> Option<Vec<i64>> {
    for r in 1..=rmax {
        let mut u = vec![-r; j];
        loop {
            if u.iter().map(|x| x.abs()).max().unwrap() == r && ok_u(rows, &u, maxd) { return Some(u.clone()); }
            let mut i = 0; while i < j { u[i] += 1; if u[i] <= r { break; } u[i] = -r; i += 1; }
            if i == j { break; }
        }
    }
    None
}
fn cmd_merge(n: usize, j: usize, b: i64, r1: i64, r2: i64, control: bool) {
    // canonical sign reps of nonzero rows in [-b,b]^j
    let mut reps: Vec<Vec<i64>> = vec![];
    let mut x = vec![-b; j];
    loop {
        let first = x.iter().find(|&&c| c != 0);
        if let Some(&f) = first { if f > 0 { reps.push(x.clone()); } }
        let mut i = 0; while i < j { x[i] += 1; if x[i] <= b { break; } x[i] = -b; i += 1; }
        if i == j { break; }
    }
    let maxd = if control { n - j } else { n - j + 1 };
    let mut idx = vec![0usize; n];
    let (mut tot, mut fail1, mut fail2) = (0u64, 0u64, 0u64);
    let mut ex: Vec<Vec<Vec<i64>>> = vec![];
    let mut maxr_used = 0i64;
    'outer: loop {
        let rows: Vec<Vec<i64>> = idx.iter().map(|&i| reps[i].clone()).collect();
        if rank(&rows, j) == j {
            tot += 1;
            match find_u(&rows, j, r1, maxd) {
                Some(_) => {}
                None => { fail1 += 1;
                    match find_u(&rows, j, r2, maxd) { Some(u) => { maxr_used = maxr_used.max(u.iter().map(|x| x.abs()).max().unwrap()); } None => { fail2 += 1; if ex.len() < 3 { ex.push(rows.clone()); } } } }
            }
        }
        // next multiset (non-decreasing idx)
        let mut p = n; loop { if p == 0 { break 'outer; } p -= 1; if idx[p] + 1 < reps.len() { let v = idx[p] + 1; for q in p..n { idx[q] = v; } break; } }
    }
    println!("MERGE n={} j={} entries in [-{},{}] control_fewer_values={}: matrices(rank j, row-multisets up to sign)={} ; no u with box<= {}: {} ; still none with box <= {}: {} ; max box needed beyond r1: {} ; examples {:?}", n, j, b, b, control, tot, r1, fail1, r2, fail2, maxr_used, ex);
}
fn cmd_merge_rand(n: usize, j: usize, b: i64, cnt: u64, seed: u64, r2: i64) {
    let mut rng = Rng(seed); let (mut tot, mut fail) = (0u64, 0u64); let mut maxr = 0;
    for _ in 0..cnt {
        let rows: Vec<Vec<i64>> = (0..n).map(|_| loop { let r: Vec<i64> = (0..j).map(|_| (rng.next() % (2 * b as u64 + 1)) as i64 - b).collect(); if r.iter().any(|&c| c != 0) { break r; } }).collect();
        if rank(&rows, j) != j { continue; } tot += 1;
        match find_u(&rows, j, r2, n - j + 1) { Some(u) => { maxr = maxr.max(u.iter().map(|x| x.abs()).max().unwrap()); } None => { fail += 1; println!("  FAIL {:?}", rows); } }
    }
    println!("MERGE-RANDOM n={} j={} b={} : {} rank-j matrices, failures within box {}: {}; max box needed {}", n, j, b, tot, r2, fail, maxr);
}

fn main() {
    let a: Vec<String> = env::args().collect();
    match a[1].as_str() {
        "ml" => cmd_ml(parse(&a[2])),
        "selftest" => selftest(),
        "win" => cmd_win(a[2].parse().unwrap(), a[3].parse().unwrap()),
        "merge" => cmd_merge(a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap(), a.get(7).map_or(false, |s| s == "control")),
        "mergerand" => cmd_merge_rand(a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap(), a[7].parse().unwrap()),
        _ => println!("unknown"),
    }
}
