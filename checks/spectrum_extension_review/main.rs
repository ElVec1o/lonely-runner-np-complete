// hostile-referee code. Exact integer arithmetic, overflow checks ON. Own derivation of Lemma 2 point set.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

type Fr = (i64, i64);
fn gcd(a: i64, b: i64) -> i64 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn red(n: i64, d: i64) -> Fr { let g = gcd(n, d); if g == 0 { (0, 1) } else { (n / g, d / g) } }
fn egcd(a: i64, b: i64) -> (i64, i64, i64) { if b == 0 { (a, 1, 0) } else { let (g, x, y) = egcd(b, a % b); (g, y, x - (a / b) * y) } }
fn lt(a: Fr, b: Fr) -> bool { a.0 * b.1 < b.0 * a.1 }

/// ML of integer speeds (exact). Candidate points t=k/w, w in {2v_i, v_i+-v_j}, k=0..w-1.
fn ml1(v: &[i64]) -> Fr {
    let mut ws = BTreeSet::new();
    for i in 0..v.len() {
        ws.insert(2 * v[i].abs());
        for j in i + 1..v.len() { ws.insert((v[i] + v[j]).abs()); ws.insert((v[i] - v[j]).abs()); }
    }
    ws.remove(&0);
    let (mut bn, mut bd) = (0i64, 1i64);
    for &w in &ws {
        for k in 0..w {
            let mut mn = w; let mut ok = true;
            for &x in v {
                let r = (x.abs() * k) % w; let d = r.min(w - r);
                if d * bd < bn * w { ok = false; break; }
                if d < mn { mn = d; }
            }
            if ok && mn * bd > bn * w { bn = mn; bd = w; }
        }
    }
    red(bn, bd)
}

struct Res { ml: Fr, maxs: Vec<(i64, i64, i64)> }

fn wset(rows: &[[i64; 2]], use_sum: bool, use_diff: bool, use_dbl: bool) -> Vec<[i64; 2]> {
    let mut s: BTreeSet<(i64, i64)> = BTreeSet::new();
    let norm = |x: i64, y: i64| if x > 0 || (x == 0 && y > 0) { (x, y) } else { (-x, -y) };
    for i in 0..rows.len() {
        if use_dbl { s.insert(norm(2 * rows[i][0], 2 * rows[i][1])); }
        for j in i + 1..rows.len() {
            if use_sum { s.insert(norm(rows[i][0] + rows[j][0], rows[i][1] + rows[j][1])); }
            if use_diff { s.insert(norm(rows[i][0] - rows[j][0], rows[i][1] - rows[j][1])); }
        }
    }
    s.remove(&(0, 0));
    s.into_iter().map(|(x, y)| [x, y]).collect()
}

fn ml2_w(rows: &[[i64; 2]], ws: &[[i64; 2]]) -> Res {
    let (mut bn, mut bd) = (0i64, 1i64);
    let mut maxs: Vec<(i64, i64, i64)> = Vec::new();
    for p in 0..ws.len() {
        for q in p + 1..ws.len() {
            let (w1, w2, v1, v2) = (ws[p][0], ws[p][1], ws[q][0], ws[q][1]); // w=(w1,w2), w'=(v1,v2)
            let det = w1 * v2 - w2 * v1;
            if det == 0 { continue; }
            let dd = det.abs();
            let (d, x1, x2) = egcd(v1, v2); // x1*v1+x2*v2 = +-d
            let d_abs = d.abs();
            let bcoord = x1 * w1 + x2 * w2; // first coord of vector with second coord = d (up to sign)
            let _ = bcoord;
            let a = dd / d_abs;
            // r_i = (a1*v2 - a2*v1, -a1*w2 + a2*w1)
            let n = rows.len();
            let mut r = [[0i64; 2]; 8];
            for i in 0..n { r[i][0] = rows[i][0] * v2 - rows[i][1] * v1; r[i][1] = -rows[i][0] * w2 + rows[i][1] * w1; }
            for y in 0..d_abs {
                for x in 0..a {
                    let mut mn = dd; let mut ok = true;
                    for i in 0..n {
                        let nn = (r[i][0] * x + r[i][1] * y).rem_euclid(dd);
                        let dist = nn.min(dd - nn);
                        if dist * bd < bn * dd { ok = false; break; }
                        if dist < mn { mn = dist; }
                    }
                    if !ok { continue; }
                    let lhs = mn * bd; let rhs = bn * dd;
                    if lhs > rhs { bn = mn; bd = dd; maxs.clear(); }
                    if lhs >= rhs {
                        let mut s1 = v2 * x - w2 * y; let mut s2 = -v1 * x + w1 * y;
                        if det < 0 { s1 = -s1; s2 = -s2; }
                        maxs.push((s1.rem_euclid(dd), s2.rem_euclid(dd), dd));
                    }
                }
            }
        }
    }
    Res { ml: red(bn, bd), maxs }
}
fn ml2(rows: &[[i64; 2]]) -> Res { let ws = wset(rows, true, true, true); ml2_w(rows, &ws) }

fn rank2(rows: &[[i64; 2]]) -> bool { for i in 0..rows.len() { for j in i + 1..rows.len() { if rows[i][0] * rows[j][1] - rows[i][1] * rows[j][0] != 0 { return true; } } } false }

/// Lemma 4 hypothesis: exists maximiser u*, pair i<j, sign s with b=a_i - s a_j != 0 and b0.u* in Z (b0 = b/gcd).
fn hyp(rows: &[[i64; 2]], maxs: &[(i64, i64, i64)]) -> bool {
    for &(n1, n2, dd) in maxs {
        for i in 0..rows.len() { for j in i + 1..rows.len() { for s in [1i64, -1] {
            let b = [rows[i][0] - s * rows[j][0], rows[i][1] - s * rows[j][1]];
            if b == [0, 0] { continue; }
            let g = gcd(b[0], b[1]);
            let (b0, b1) = (b[0] / g, b[1] / g);
            if (b0 * n1 + b1 * n2).rem_euclid(dd) == 0 { return true; }
        }}}
    }
    false
}
/// best ML_1 over the 12 coincidence lines (direction w perp b0), 0 if A w has a zero entry
fn best_coinc(rows: &[[i64; 2]]) -> Fr {
    let mut best = (0i64, 1i64);
    for i in 0..rows.len() { for j in i + 1..rows.len() { for s in [1i64, -1] {
        let b = [rows[i][0] - s * rows[j][0], rows[i][1] - s * rows[j][1]];
        if b == [0, 0] { continue; }
        let g = gcd(b[0], b[1]);
        let w = [-b[1] / g, b[0] / g];
        let sp: Vec<i64> = rows.iter().map(|a| (a[0] * w[0] + a[1] * w[1]).abs()).collect();
        if sp.iter().any(|&x| x == 0) { continue; }
        let m = ml1(&sp);
        if lt(best, m) { best = m; }
    }}}
    best
}

fn triple_set(n: i64) -> HashSet<Fr> {
    let mut set = HashSet::new();
    for a in 1..=n { for b in a..=n { for c in b..=n {
        if gcd(gcd(a, b), c) != 1 { continue; }
        set.insert(ml1(&[a, b, c]));
    }}}
    set
}

fn fmt(f: Fr) -> String { format!("{}/{}", f.0, f.1) }

fn rowlist(k: i64) -> Vec<[i64; 2]> {
    let mut r = vec![];
    for x in -k..=k { for y in -k..=k { if (x > 0 || (x == 0 && y > 0)) { r.push([x, y]); } } }
    r
}

// ---------- BnB independent upper/lower bound for ML_2 ----------
fn bnb(rows: &[[i64; 2]], eps_units: i64) -> (i64, i64) {
    let s: i64 = 1 << 20;
    let l1: Vec<i64> = rows.iter().map(|a| a[0].abs() + a[1].abs()).collect();
    let mut lb = 0i64; let mut ubmax = 0i64;
    let mut stack = vec![(0i64, 0i64, s)];
    while let Some((x0, y0, side)) = stack.pop() {
        let h = side / 2; let cx = x0 + h; let cy = y0 + h;
        let mut f = s; let mut ub = s;
        for (i, a) in rows.iter().enumerate() {
            let t = (a[0] * cx + a[1] * cy).rem_euclid(s); let d = t.min(s - t);
            if d < f { f = d; }
            let u = d + l1[i] * h; if u < ub { ub = u; }
        }
        if f > lb { lb = f; }
        if ub <= lb + eps_units { if ub > ubmax { ubmax = ub; } continue; }
        if side >= 2 { let hh = side / 2; for (dx, dy) in [(0, 0), (hh, 0), (0, hh), (hh, hh)] { stack.push((x0 + dx, y0 + dy, hh)); } }
    }
    (lb, s)
}

struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn range(&mut self, lo: i64, hi: i64) -> i64 { lo + (self.next() % ((hi - lo + 1) as u64)) as i64 } }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("");
    let ai = |i: usize| -> i64 { args[i].parse().unwrap() };
    match mode {
        "selftest" => selftest(),
        "validate" => validate(ai(2) as usize, ai(3), ai(4) as u64),
        "sweep" => sweep(ai(2), ai(3), ai(4) as usize),
        "example" => example(),
        "un" => un(ai(2), ai(3), ai(4)),
        "kravitz" => kravitz(ai(2), ai(3)),
        "fs" => fs(ai(2), ai(3)),
        "three14" => three14(ai(2)),
        "controls" => controls(),
        "cons" => { let k=ai(2); let rows=rowlist(k); let nr=rows.len(); let next=AtomicUsize::new(0); let bad=AtomicUsize::new(0); let tot=AtomicUsize::new(0); std::thread::scope(|sc| { for _ in 0..3 { sc.spawn(|| { loop { let i=next.fetch_add(1,Ordering::SeqCst); if i>=nr {break;} for j in i..nr { for l in j..nr { for m in l..nr { let a=[rows[i],rows[j],rows[l],rows[m]]; if !rank2(&a) {continue;} let r=ml2(&a); let h=hyp(&a,&r.maxs); let c=best_coinc(&a)==r.ml; tot.fetch_add(1,Ordering::SeqCst); if h!=c { bad.fetch_add(1,Ordering::SeqCst); } }}} } }); } }); println!("cons K={}: matrices {} ; (hyp via identity component) != (max_w ML1(Aw)==ML2): {}", k, tot.load(Ordering::SeqCst), bad.load(Ordering::SeqCst)); }
        "above" => { let n=ai(2); let mut best=(1i64,1i64); let mut who=vec![]; for a in 1..=n { for b in a..=n { for c in b..=n { for d in c..=n { if gcd(gcd(a,b),gcd(c,d))!=1 {continue;} let m=ml1(&[a,b,c,d]); if lt((1,5),m) { if lt(m,best) {best=m; who=vec![(a,b,c,d)];} else if m==best && who.len()<4 {who.push((a,b,c,d));} } }}}} println!("smallest ML>1/5 among primitive 4-sets entries<={}: {} by {:?}", n, fmt(best), who); }
        "rows" => { let rows: Vec<[i64;2]> = (0..4).map(|i| [ai(2+2*i), ai(3+2*i)]).collect(); let r = ml2(&rows); let (lb,sc)=bnb(&rows, (1<<20)/2048); println!("rows {:?} ML2={} hyp={} bestcoinc={} bnb lb={}/{}", rows, fmt(r.ml), hyp(&rows,&r.maxs), fmt(best_coinc(&rows)), lb, sc); let mut u=BTreeSet::new(); for &(a,b,d) in &r.maxs { let g=gcd(gcd(a,b),d).max(1); u.insert((a/g,b/g,d/g)); } println!("maximisers {:?}", u); }
        _ => eprintln!("modes: selftest validate sweep example un kravitz fs three14 controls"),
    }
}

fn selftest() {
    // known values
    assert_eq!(ml1(&[1, 2, 3]), (1, 4)); assert_eq!(ml1(&[1, 2]), (1, 3)); assert_eq!(ml1(&[1, 6, 11]), (5, 12));
    assert_eq!(ml1(&[1, 2, 6]), (2, 7)); assert_eq!(ml1(&[1, 3, 4]), (2, 7)); assert_eq!(ml1(&[1]), (1, 2));
    assert_eq!(ml1(&[1, 2, 3, 4]), (1, 5)); assert_eq!(ml1(&[1, 2, 3, 4, 5]), (1, 6));
    // ml1 vs brute grid with huge denominator-lcm for random speed sets
    let mut rng = Rng(88172645463325252);
    for _ in 0..200 {
        let n = rng.range(2, 4) as usize; let v: Vec<i64> = (0..n).map(|_| rng.range(1, 14)).collect();
        let m = ml1(&v);
        // brute: grid with N = lcm of all w
        let mut l = 1i64; for i in 0..n { for w in [2 * v[i], ] { l = l / gcd(l, w) * w; } for j in i + 1..n { for w in [v[i] + v[j], (v[i] - v[j]).abs()] { if w > 0 { l = l / gcd(l, w) * w; } } } }
        let mut best = (0i64, 1i64);
        for k in 0..l { let mut mn = l; for &x in &v { let r = (x * k) % l; mn = mn.min(r.min(l - r)); } if lt(best, red(mn, l)) { best = red(mn, l); } }
        assert_eq!(best, m, "ml1 mismatch {:?}", v);
    }
    println!("selftest ml1 OK (200 random sets vs lcm-grid)");
    // 1-D matrices embedded: rows (a,0) => ML_2 should equal min?? product torus: rows (a,0),(0,b): ML_2 = min(ML(a),ML(b))? = 1/2 each => 1/2
    let r = ml2(&[[1, 0], [0, 1], [1, 1], [1, -1]]);
    println!("ML2 of rows (1,0),(0,1),(1,1),(1,-1) = {}", fmt(r.ml));
    println!("selftest done");
}

/// random matrices: vertex lemma vs BnB (independent) and grid lower bound
fn validate(count: usize, k: i64, seed: u64) {
    let mut rng = Rng(seed | 1);
    let (mut bad, mut checked, mut maxwidth) = (0, 0, 0i64);
    let eps = (1i64 << 20) / 2048;
    for _ in 0..count {
        let mut rows = vec![];
        while rows.len() < 4 { let r = [rng.range(-k, k), rng.range(-k, k)]; if r != [0, 0] { rows.push(r); } }
        if !rank2(&rows) { continue; }
        let res = ml2(&rows);
        let (lb, s) = bnb(&rows, eps);
        // check lb <= ML*s <= lb+eps  (ML = n/d)
        let (n, d) = res.ml;
        let lo_ok = lb * d <= n * s; let hi_ok = n * s <= (lb + eps) * d;
        // grid lower bound N=210
        let nn = 210i64; let mut gmax = (0i64, 1i64);
        for x in 0..nn { for y in 0..nn {
            let mut mn = nn; for a in &rows { let t = (a[0] * x + a[1] * y).rem_euclid(nn); mn = mn.min(t.min(nn - t)); }
            if lt(gmax, (mn, nn)) { gmax = (mn, nn); }
        }}
        let grid_ok = !lt(res.ml, gmax);
        checked += 1;
        if !(lo_ok && hi_ok && grid_ok) { bad += 1; println!("MISMATCH rows={:?} ml={} lb/s={}/{} grid={}", rows, fmt(res.ml), lb, s, fmt(gmax)); }
        maxwidth = maxwidth.max(((lb + eps) * d - n * s).max(0));
    }
    println!("validate: checked {} random rank-2 matrices (entries <= {}), mismatches {}", checked, k, bad);
}

fn sweep(k: i64, tn: i64, nthreads: usize) {
    let rows = rowlist(k);
    let nr = rows.len();
    println!("K={} distinct rows up to sign: {}", k, nr);
    let next = AtomicUsize::new(0);
    #[derive(Default)]
    struct Acc { total: u64, vals: BTreeMap<Fr, (u64, i64, [[i64; 2]; 4])>, fail_by_max: BTreeMap<i64, u64>, fail_vals: BTreeSet<Fr>, fail_min: Option<Fr>, fail_ex: Vec<[[i64; 2]; 4]> }
    let global = Mutex::new(Acc::default());
    std::thread::scope(|sc| {
        for _ in 0..nthreads {
            sc.spawn(|| {
                let mut loc = Acc::default();
                loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    if i >= nr { break; }
                    for j in i..nr { for l in j..nr { for m in l..nr {
                        let a = [rows[i], rows[j], rows[l], rows[m]];
                        if !rank2(&a) { continue; }
                        loc.total += 1;
                        let res = ml2(&a);
                        let me = a.iter().map(|r| r[0].abs().max(r[1].abs())).max().unwrap();
                        let e = loc.vals.entry(res.ml).or_insert((0, 100, a));
                        e.0 += 1; if me < e.1 { e.1 = me; e.2 = a; }
                        if !hyp(&a, &res.maxs) {
                            *loc.fail_by_max.entry(me).or_insert(0) += 1;
                            loc.fail_vals.insert(res.ml);
                            if loc.fail_min.map_or(true, |f| lt(res.ml, f)) { loc.fail_min = Some(res.ml); loc.fail_ex = vec![a]; }
                        }
                    }}}
                }
                let mut g = global.lock().unwrap();
                g.total += loc.total;
                for (v, (c, me, a)) in loc.vals { let e = g.vals.entry(v).or_insert((0, 100, a)); e.0 += c; if me < e.1 { e.1 = me; e.2 = a; } }
                for (m, c) in loc.fail_by_max { *g.fail_by_max.entry(m).or_insert(0) += c; }
                g.fail_vals.extend(loc.fail_vals);
                if let Some(f) = loc.fail_min { if g.fail_min.map_or(true, |x| lt(f, x)) { g.fail_min = Some(f); g.fail_ex = loc.fail_ex; } }
            });
        }
    });
    let g = global.into_inner().unwrap();
    println!("rank-2 row multisets: {}", g.total);
    println!("distinct ML2 values: {}", g.vals.len());
    let mut cum = 0;
    for kk in 1..=k { let c = g.vals.values().filter(|v| v.1 <= kk).count(); let tot: u64 = 0; let _ = tot; println!("  entries<={}: distinct values {}", kk, c); cum += 1; }
    let _ = cum;
    let mut fc = 0u64;
    for kk in 1..=k { fc += g.fail_by_max.get(&kk).copied().unwrap_or(0); println!("  Lemma-4 hypothesis FAILS, entries<={}: {}", kk, fc); }
    println!("failure min ML2 = {:?} example {:?}; distinct failure values {}", g.fail_min.map(fmt), g.fail_ex, g.fail_vals.len());
    // low values
    let third = (1, 3);
    let low: Vec<Fr> = g.vals.keys().cloned().filter(|&f| lt(f, third)).collect();
    let ok_form = low.iter().all(|f| f.1 == 3 * f.0 + 1);
    println!("values < 1/3: {} ; all of form s/(3s+1): {}", low.len(), ok_form);
    println!("low list: {}", low.iter().map(|&f| fmt(f)).collect::<Vec<_>>().join(" "));
    // triple membership
    let ts = triple_set(tn);
    println!("triple set (speeds<={}, gcd 1): {} distinct ML values", tn, ts.len());
    let missing: Vec<Fr> = g.vals.keys().cloned().filter(|f| !ts.contains(f)).collect();
    println!("ML2 values NOT equal to ML of any triple <= {}: {}  {:?}", tn, missing.len(), missing.iter().map(|&f| fmt(f)).collect::<Vec<_>>());
    let fmiss: Vec<Fr> = g.fail_vals.iter().cloned().filter(|f| !ts.contains(f)).collect();
    println!("failure-matrix values not in triple set: {}", fmiss.len());
    println!("failure distinct values: {}", g.fail_vals.iter().map(|&f| fmt(f)).collect::<Vec<_>>().join(" "));
    println!("ALL VALUES (value count minentry example):");
    for (v, (c, me, a)) in &g.vals { println!("V {} {} {} {:?}", fmt(*v), c, me, a); }
}

fn example() {
    let a = [[0, 1], [1, 0], [3, -5], [3, 5]];
    let r = ml2(&a);
    println!("rows {:?}: ML2 = {}, #maximiser vertices {}", a, fmt(r.ml), r.maxs.len());
    let mut uniq: BTreeSet<(i64, i64, i64)> = BTreeSet::new();
    for &(n1, n2, d) in &r.maxs { let g = gcd(gcd(n1, n2), d); uniq.insert((n1 / g.max(1), n2 / g.max(1), d / g.max(1))); }
    for &(n1, n2, d) in &r.maxs { println!("  maximiser u=({}/{}, {}/{}) -> dists: {:?}", n1, d, n2, d, a.iter().map(|row| { let t = (row[0]*n1+row[1]*n2).rem_euclid(d); fmt(red(t.min(d-t), d)) }).collect::<Vec<_>>()); }
    println!("hyp holds: {}", hyp(&a, &r.maxs));
    println!("best coincidence ML_1: {}", fmt(best_coinc(&a)));
    // list all 12 lines
    for i in 0..4 { for j in i+1..4 { for s in [1i64,-1] {
        let b = [a[i][0] - s*a[j][0], a[i][1] - s*a[j][1]];
        if b == [0,0] { println!(" pair {},{} sign {}: b=0", i,j,s); continue; }
        let g = gcd(b[0], b[1]); let w = [-b[1]/g, b[0]/g];
        let sp: Vec<i64> = a.iter().map(|x| (x[0]*w[0]+x[1]*w[1]).abs()).collect();
        let m = if sp.iter().any(|&x| x==0) { (0,1) } else { ml1(&sp) };
        println!(" pair {},{} sign {:+}: b={:?} w={:?} speeds={:?} ML1={}", i,j,s,b,w,sp,fmt(m));
    }}}
    println!("ML(1,6,11) = {}", fmt(ml1(&[1, 6, 11])));
    // exhaustive search over triples for value 5/12 below speeds 30
    let mut found = vec![];
    for x in 1..=40 { for y in x..=40 { for z in y..=40 { if gcd(gcd(x,y),z)==1 && ml1(&[x,y,z]) == (5,12) { found.push((x,y,z)); } } } }
    println!("triples <=40 with ML=5/12: {:?}", &found[..found.len().min(10)]);
    // hand-proof grid check: any u with all four distances > 5/12 ? exhaustive on grid denominators 12*k
    let n = 12 * 20i64; let mut cnt = 0;
    for x in 0..n { for y in 0..n { let mut mn = n; for r in &a { let t = (r[0]*x + r[1]*y).rem_euclid(n); mn = mn.min(t.min(n-t)); } if mn * 12 > 5 * n { cnt += 1; } } }
    println!("grid {}x{}: points with F > 5/12: {}", n, n, cnt);
}

fn un(n: i64, pm: i64, qm: i64) {
    let mut bad = 0; let mut total = 0; let mut vals: BTreeSet<Fr> = BTreeSet::new();
    for p in 1..=pm { for q in 1..=qm {
        if gcd(p, q) != 1 { continue; }
        let mut v: Vec<i64> = (1..n).map(|l| l * p).collect(); v.push(q);
        let m = ml1(&v);
        let pred = if p == 1 && q % n == 0 { let s = q / n; red(s, n * s + 1) } else { (1, n) };
        total += 1; vals.insert(m);
        if m != pred { bad += 1; println!("MISMATCH n={} p={} q={} got {} pred {}", n, p, q, fmt(m), fmt(pred)); }
    }}
    // spectrum in D-offset terms: x with D = D(U)+1/x : 1/x = 1/n - ML
    let mut xs: BTreeSet<i64> = BTreeSet::new(); let mut nonint = 0;
    for &(a, b) in &vals { if (a, b) == (1, n) { continue; } let num = b - n * a; let den = n * b; let g = gcd(num, den); if (num / g) == 1 { xs.insert(den / g); } else { nonint += 1; } }
    let predx: BTreeSet<i64> = (0..).map(|s| n * n * s + n * n + n).take_while(|&x| x <= *xs.iter().max().unwrap_or(&0)).collect();
    println!("U_{}: lines tested {} (p<={}, q<={}), pointwise mismatches {}", n, total, pm, qm, bad);
    println!("  distinct ML values {} ; offsets 1/x with non-unit numerator {}; x set == Prog({},{}) truncated: {} (x max {:?}, count {})", vals.len(), nonint, n*n, n*n+n, xs == predx, xs.iter().max(), xs.len());
}

fn kravitz(nmax: i64, smax: i64) {
    let mut bad = 0; let mut tot = 0;
    for n in 2..=nmax { for s in 1..=smax {
        let mut v: Vec<i64> = (1..n).collect(); v.push(n * s);
        tot += 1;
        if ml1(&v) != red(s, n * s + 1) { bad += 1; println!("Kravitz formula MISMATCH n={} s={} got {}", n, s, fmt(ml1(&v))); }
    }}
    println!("Kravitz ML(1..n-1,ns)=s/(ns+1): {} cases n<= {}, s<= {}, mismatches {}", tot, nmax, smax, bad);
}

fn fs(pm: i64, qm: i64) {
    println!("Fan-Sun sets (8,4s+3,4s+11,4s+19): exact ML vs (2s+7)/(8s+30) [= 1/4-1/(16s+60)] and (2s+9)/(8s+30):");
    for s in 0..=8i64 {
        let v = [8, 4 * s + 3, 4 * s + 11, 4 * s + 19];
        let m = ml1(&v);
        println!("  s={} v={:?} ML={} (2s+7)/(8s+30)={} match1={} (2s+9)/(8s+30)={} match2={}", s, v, fmt(m), fmt(red(2*s+7, 8*s+30)), m == red(2*s+7, 8*s+30), fmt(red(2*s+9, 8*s+30)), m == red(2*s+9, 8*s+30));
    }
    println!("  s=-1: ML(7,1,8,15) = {} (5/22 claimed)", fmt(ml1(&[7, 1, 8, 15])));
    let a = [[1, 0], [0, 1], [1, 1], [2, 1]];
    let r = ml2(&a);
    println!("ML_2(U_FS rows) = {} -> D(U_FS) = 1/2 - ML", fmt(r.ml));
    // lines
    let mut gtq = 0; let mut total = 0;
    let mut xs: BTreeMap<i64, (i64, i64)> = BTreeMap::new(); let mut weird: Vec<(i64, i64, Fr)> = vec![]; let mut eq14 = 0;
    for p in 1..=pm { for q in -qm..=qm {
        if q == 0 || p + q == 0 || 2 * p + q == 0 || gcd(p, q.abs()) != 1 { continue; }
        let v = [p, q.abs(), (p + q).abs(), (2 * p + q).abs()];
        let m = ml1(&v); total += 1;
        if lt((1, 4), m) { gtq += 1; }
        if m == (1, 4) { eq14 += 1; continue; }
        // 1/4 - ML = (b-4a)/(4b): x = 4b/(b-4a)
        let num = m.1 - 4 * m.0; let den = 4 * m.1; let g = gcd(num, den);
        if num / g == 1 { xs.entry(den / g).or_insert((p, q)); } else { weird.push((p, q, m)); }
    }}
    println!("U_FS lines p<={}, |q|<={}: {} lines; ML>1/4: {}; ML==1/4: {}; ML<1/4 with non-unit-numerator offset: {} {:?}", pm, qm, total, gtq, eq14, weird.len(), &weird[..weird.len().min(5)]);
    let pred = |x: i64| x == 20 || (x >= 36 && (x - 36) % 8 == 0);
    let outside: Vec<i64> = xs.keys().cloned().filter(|&x| !pred(x)).collect();
    println!("  attained x values: {}; attained x NOT in {{20}} u {{36,44,52,...}}: {:?}", xs.len(), outside);
    let mut first_missing = None; let xmax = *xs.keys().max().unwrap();
    let mut x = 20; while x <= xmax { if pred(x) && !xs.contains_key(&x) { first_missing = Some(x); break; } x += 4; }
    println!("  x max attained {}, first predicted x (<=xmax) not attained: {:?}", xmax, first_missing);
    println!("  attained x small: {:?}", xs.iter().take(12).map(|(x, l)| format!("{}@{:?}", x, l)).collect::<Vec<_>>());
    println!("  x=28 attained: {} ; x=12 attained: {}", xs.contains_key(&28), xs.contains_key(&12));
}

fn three14(n: i64) {
    let mut found = vec![];
    for a in 1..=n { for b in a..=n { for c in b..=n { for d in c..=n {
        if gcd(gcd(a, b), gcd(c, d)) != 1 { continue; }
        if ml1(&[a, b, c, d]) == (3, 14) { found.push((a, b, c, d)); }
    }}}}
    println!("4-sets (gcd 1, entries<={}) with ML = 3/14: {} {:?}", n, found.len(), &found[..found.len().min(10)]);
}

fn controls() {
    let mut rng = Rng(0x9E3779B97F4A7C15);
    let (mut d_sumdiff, mut d_dbl, mut tot) = (0, 0, 0);
    for _ in 0..300 {
        let mut rows = vec![]; while rows.len() < 4 { let r = [rng.range(-5, 5), rng.range(-5, 5)]; if r != [0, 0] { rows.push(r); } }
        if !rank2(&rows) { continue; }
        tot += 1;
        let full = ml2(&rows).ml;
        let w1 = wset(&rows, false, false, true);   // drop a_i +- a_j lines
        if w1.len() >= 2 { let r1 = ml2_w(&rows, &w1).ml; if r1 != full { d_sumdiff += 1; } } else { d_sumdiff += 1; }
        let w2 = wset(&rows, true, true, false);    // drop 2a_i lines
        let r2 = ml2_w(&rows, &w2).ml; if r2 != full { d_dbl += 1; }
    }
    println!("CONTROL drop (a_i+-a_j): answer changes on {}/{} (expect >0)", d_sumdiff, tot);
    println!("CONTROL drop (2a_i): answer changes on {}/{} (expect >=0, informative)", d_dbl, tot);
    // lemma-4 control: example must fail, a coincident matrix must hold
    let ex = [[0, 1], [1, 0], [3, -5], [3, 5]]; let r = ml2(&ex);
    println!("CONTROL hyp on 5/12 example (expect false): {}", hyp(&ex, &r.maxs));
    let co = [[1, 0], [0, 1], [1, 1], [1, 2]]; let r2 = ml2(&co);
    println!("CONTROL hyp on rows (1,0),(0,1),(1,1),(1,2) ML2={} (expect true): {}", fmt(r2.ml), hyp(&co, &r2.maxs));
    // planted values: not in triple set
    let ts = triple_set(60);
    for f in [(7, 23), (5, 12), (3, 14), (1, 3), (100001, 300000)] { println!("CONTROL triple-membership {} (speeds<=60): {}", fmt(f), ts.contains(&f)); }
    // wrong formula controls
    let mut bad = 0; for s in 1..=10 { if ml1(&[1, 2, 3 * s]) != red(s, 3 * s + 2) { bad += 1; } }
    println!("CONTROL wrong Kravitz s/(3s+2) rejected in {}/10 (expect 10)", bad);
    let mut bad2 = 0; for s in 0..=8 { if ml1(&[8, 4*s+3, 4*s+11, 4*s+19]) != red(2*s+9, 8*s+30) { bad2 += 1; } }
    println!("CONTROL wrong FS (2s+9)/(8s+30) rejected in {}/9 (expect 9)", bad2);
    // 1/3 low-form control: value 1/3+... a 3-speed value below 1/3 not s/(3s+1)? scan triples<=100
    let mut off = 0; for a in 1..=60 { for b in a..=60 { for c in b..=60 { if gcd(gcd(a,b),c)!=1 {continue;} let m = ml1(&[a,b,c]); if lt(m,(1,3)) && m.1 != 3*m.0+1 { off += 1; } }}}
    println!("CONTROL Kravitz 3-speed dichotomy: triples<=60 with ML<1/3 not s/(3s+1): {} (expect 0)", off);
    let mut off4 = 0; for a in 1..=14 { for b in a..=14 { for c in b..=14 { for d in c..=14 { if gcd(gcd(a,b),gcd(c,d))!=1 {continue;} let m = ml1(&[a,b,c,d]); if lt(m,(1,4)) && lt((1,5), m) { off4 += 1; } }}}}
    println!("INFO: 4-sets<=14 with 1/5<ML<1/4: {}", off4);
}
