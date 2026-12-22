// Own code. Exact integer arithmetic (i128, checked), no floats. Modes: gap, enumgap, lemma1, poly, amp.
use std::collections::BTreeSet;
use std::env;
use std::time::Instant;

type I = i128;

fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn mul(a: I, b: I) -> I { a.checked_mul(b).expect("overflow") }
fn lcm(a: I, b: I) -> I { mul(a / gcd(a, b), b) }
fn fdiv(a: I, b: I) -> I { // floor, b>0
    let q = a / b; if (a % b != 0) && (a < 0) { q - 1 } else { q } }
// fractions (n,d) d>0
type Fr = (I, I);
fn le(a: Fr, b: Fr) -> bool { mul(a.0, b.1) <= mul(b.0, a.1) }
fn fmax(a: Fr, b: Fr) -> Fr { if le(a, b) { b } else { a } }
fn fmin(a: Fr, b: Fr) -> Fr { if le(a, b) { a } else { b } }

struct Ctx { p: I, q: I, nodes: u64, leaves: Vec<(Fr, Fr)>, collect: bool, witness: Option<Fr>, budget: u64, aborted: bool }

fn dfs(sp: &[I], idx: usize, lo: Fr, hi: Fr, c: &mut Ctx) -> bool {
    c.nodes += 1;
    if c.budget > 0 && c.nodes > c.budget { c.aborted = true; return true; }
    if idx == sp.len() {
        if c.collect { c.leaves.push((lo, hi)); return false; }
        c.witness = Some(lo); return true;
    }
    let v = sp[idx];
    let mlo = fdiv(mul(lo.0, v), lo.1) - 1;
    let mhi = fdiv(mul(hi.0, v), hi.1);
    let (p, q) = (c.p, c.q);
    let mut m = mlo;
    while m <= mhi {
        let left: Fr = (mul(m, q) + p, mul(q, v));
        let right: Fr = (mul(m + 1, q) - p, mul(q, v));
        let l = fmax(lo, left); let r = fmin(hi, right);
        if le(l, r) { if dfs(sp, idx + 1, l, r, c) { return true; } }
        m += 1;
    }
    false
}

// feasible set of {t in [0,half]: ||t v||>=p/q for all v}; speeds sorted ascending
fn decide(sp: &[I], p: I, q: I, budget: u64) -> (Option<Fr>, u64, bool) {
    let mut c = Ctx { p, q, nodes: 0, leaves: vec![], collect: false, witness: None, budget, aborted: false };
    dfs(sp, 0, (0, 1), (1, 2), &mut c);
    (c.witness, c.nodes, c.aborted)
}
fn leaves(sp: &[I], p: I, q: I, full: bool) -> Vec<(Fr, Fr)> {
    let mut c = Ctx { p, q, nodes: 0, leaves: vec![], collect: true, witness: None, budget: 0, aborted: false };
    dfs(sp, 0, (0, 1), if full { (1, 1) } else { (1, 2) }, &mut c);
    c.leaves
}
// independent verification of a witness: ||t v|| >= p/q for all v
fn verify(sp: &[I], t: Fr, p: I, q: I) -> bool {
    for &v in sp {
        let den = mul(t.1, q);
        // t v = t.0 v / t.1 ; frac numerator over t.1
        let r = mul(t.0, v).rem_euclid(t.1); // frac = r/t.1
        // need p/q <= r/t.1 <= 1-p/q
        if mul(r, q) < mul(p, t.1) { return false; }
        if mul(r, q) > mul(q - p, t.1) { return false; }
        let _ = den;
    }
    true
}

fn parse_list(s: &str) -> Vec<I> { if s == "-" || s.is_empty() { vec![] } else { s.split(',').map(|x| x.parse().unwrap()).collect() } }
fn parse_pairs(s: &str) -> Vec<(I, I)> { if s == "-" || s.is_empty() { vec![] } else { s.split(',').map(|x| { let mut it = x.split(':'); (it.next().unwrap().parse().unwrap(), it.next().unwrap().parse().unwrap()) }).collect() } }
fn parse_frac(s: &str) -> (I, I) { let mut it = s.split('/'); (it.next().unwrap().parse().unwrap(), it.next().unwrap().parse().unwrap()) }

struct Gap { speeds: Vec<I>, n_clock: usize, n_ref: usize, n_z: usize, n_x: usize, lam: I }

fn build(args: &Vec<String>) -> Gap {
    // gap C M h g k N primes Z X zmax noref clocktrunc Bp
    let cc: I = args[0].parse().unwrap();
    let m: I = args[1].parse().unwrap();
    let h: I = args[2].parse().unwrap();
    let g: I = args[3].parse().unwrap();
    let k: u32 = args[4].parse().unwrap();
    let nn: I = args[5].parse().unwrap();
    let primes = parse_list(&args[6]);
    let zset = parse_list(&args[7]);
    let xs = parse_pairs(&args[8]);
    let zmax: I = args[9].parse().unwrap(); // 0 => 2C
    let noref: bool = args[10] == "1";
    let ctrunc: I = args[11].parse().unwrap(); // 0 => none, else clock uses j<=ctrunc and k=0
    let bp_over: I = args[12].parse().unwrap(); // 0 => lcm(1..2C-1)
    let zmax = if zmax == 0 { 2 * cc } else { zmax };
    let mut bp: I = 1; for i in 1..(2 * cc) { bp = lcm(bp, i); }
    if bp_over != 0 { bp = bp_over; }
    let mut pp: I = 1; for &p in &primes { pp *= p; }
    let l = mul(h, pp);
    let lam = mul(mul(m, bp), l);
    let mut set: BTreeSet<I> = BTreeSet::new();
    let (nmax, kk) = if ctrunc > 0 { (ctrunc, 0u32) } else { (nn, k) };
    let mut nc = 0;
    for i in 0..=kk { let gi = g.pow(i); for j in 1..=nmax { if j % m != 0 { if set.insert(mul(mul(gi, j), l)) { nc += 1; } } } }
    let mut nr = 0;
    if !noref {
        let mut c = (h + m - 1) / m; // ceil(h/M)
        while 2 * c <= h - 1 { assert!(lam % h == 0); if set.insert(mul(c, lam / h)) { nr += 1; } c += 1; }
    }
    let mut nz = 0;
    for &p in &zset { assert!(lam % p == 0); if set.insert(lam / p) { nz += 1; } }
    let mut nx = 0;
    for &(r, q) in &xs {
        for z in 1..=zmax {
            // c in [1,hq): c = z mod h, c r = z mod q
            let mut found = None;
            for i in 0..q { let c = z + h * i; if (c * r - z).rem_euclid(q) == 0 { found = Some(c); break; } }
            let c = found.expect("no c");
            assert!(c >= 1 && c < h * q);
            assert!(lam % (h * q) == 0);
            if set.insert(mul(c, lam / (h * q))) { nx += 1; }
        }
    }
    Gap { speeds: set.into_iter().collect(), n_clock: nc, n_ref: nr, n_z: nz, n_x: nx, lam }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let mode = a[1].clone();
    let rest: Vec<String> = a[2..].to_vec();
    let h = std::thread::Builder::new().stack_size(512 << 20).spawn(move || run(mode, rest)).unwrap();
    h.join().unwrap();
}

fn run(mode: String, a: Vec<String>) {
    match mode.as_str() {
        "gap" => {
            let g = build(&a);
            let thr = parse_list_fr(&a[13]);
            let budget: u64 = if a.len() > 14 { a[14].parse().unwrap() } else { 0 };
            println!("n={} (clock {} ref {} Z {} X {}) maxspeed={} Lambda={}", g.speeds.len(), g.n_clock, g.n_ref, g.n_z, g.n_x, g.speeds.last().unwrap(), g.lam);
            for (p, q) in thr {
                let t0 = Instant::now();
                let (w, nodes, ab) = decide(&g.speeds, p, q, budget);
                match w {
                    _ if ab => println!("delta={}/{} UNRESOLVED(budget) nodes={} {:?}", p, q, nodes, t0.elapsed()),
                    Some(t) => println!("delta={}/{} FEASIBLE t={}/{} verify={} nodes={} {:?}", p, q, t.0, t.1, verify(&g.speeds, t, p, q), nodes, t0.elapsed()),
                    None => println!("delta={}/{} INFEASIBLE nodes={} {:?}", p, q, nodes, t0.elapsed()),
                }
            }
        }
        "enumgap" => {
            // brute-force candidate enumeration t=(m+delta)/v, independent of the DFS
            let g = build(&a);
            let thr = parse_list_fr(&a[13]);
            println!("n={}", g.speeds.len());
            for (p, q) in thr {
                let t0 = Instant::now();
                let mut found: Option<Fr> = None; let mut cand: u64 = 0;
                'o: for &v in &g.speeds {
                    let den = mul(q, v);
                    for m in 0..v { // t=(m q+p)/(q v) in [0,1)
                        cand += 1;
                        let num = mul(m, q) + p;
                        let mut ok = true;
                        for &w in &g.speeds {
                            let r = mul(num, w).rem_euclid(den);
                            if mul(r, q) < mul(p, den) || mul(r, q) > mul(q - p, den) { ok = false; break; }
                        }
                        if ok { found = Some((num, den)); break 'o; }
                    }
                }
                match found {
                    Some(t) => println!("delta={}/{} FEASIBLE(enum) t={}/{} candidates={} {:?}", p, q, t.0, t.1, cand, t0.elapsed()),
                    None => println!("delta={}/{} INFEASIBLE(enum) candidates={} {:?}", p, q, cand, t0.elapsed()),
                }
            }
        }
        "lemma1" => lemma1(&a),
        "poly" => poly(&a),
        "amp" => amp(&a),
        _ => panic!("mode"),
    }
}
fn parse_list_fr(s: &str) -> Vec<(I, I)> { s.split(',').map(|x| parse_frac(x)).collect() }

// Lemma 1 / chain test. args: M C N g k deltaP deltaQ  (clock speeds g^i j, j<=N, M !| j, i<=k)
fn lemma1(a: &Vec<String>) {
    let m: I = a[0].parse().unwrap(); let cc: I = a[1].parse().unwrap(); let n: I = a[2].parse().unwrap();
    let g: I = a[3].parse().unwrap(); let k: u32 = a[4].parse().unwrap();
    let (dp, dq): (I, I) = (a[5].parse().unwrap(), a[6].parse().unwrap());
    let mut set = BTreeSet::new();
    for i in 0..=k { for j in 1..=n { if j % m != 0 { set.insert(g.pow(i) * j); } } }
    let sp: Vec<I> = set.into_iter().collect();
    let lv = leaves(&sp, dp, dq, true);
    // radius bound: |theta| < 1/(M b N g^k); require b<=2C-1
    let gk = g.pow(k);
    let mut bad = 0; let mut maxb = 0; let mut maxratio: Fr = (0, 1);
    for (lo, hi) in &lv {
        // find a,b with gcd(a,Mb)=1 whose open ball (a/(Mb) -+ 1/(M b N gk)) contains [lo,hi]
        let mut ok = false;
        for b in 1..(2 * cc) {
            let mb = m * b;
            // candidates a near lo*mb
            let a0 = fdiv(mul(lo.0, mb), lo.1) - 1;
            for aa in a0..=(a0 + 3) {
                if gcd(aa, mb) != 1 { continue; }
                // |x - aa/mb| < 1/(mb*N*gk) for x=lo,hi
                let rad: Fr = (1, mul(mul(mb, n), gk));
                let c: Fr = (aa, mb);
                let inside = |x: Fr| -> bool {
                    // |x-c| < rad  <=> (x-c)^2 < rad^2 using sign handling
                    let dn = mul(x.0, c.1) - mul(c.0, x.1); let dd = mul(x.1, c.1);
                    let lhs = mul(dn.abs(), rad.1); let rhs = mul(rad.0, dd);
                    lhs < rhs
                };
                if inside(*lo) && inside(*hi) { ok = true; if b > maxb { maxb = b; }
                    // ratio |theta| * M b N gk at worst endpoint
                    for x in [*lo, *hi] { let dn = mul(x.0, c.1) - mul(c.0, x.1); let dd = mul(x.1, c.1); let r: Fr = (mul(mul(dn.abs(), mb), mul(n, gk)), dd); if le(maxratio, r) { maxratio = r; } }
                    break; }
            }
            if ok { break; }
        }
        if !ok { bad += 1; if bad <= 3 { println!("  component not in any allowed ball: [{}/{}, {}/{}]", lo.0, lo.1, hi.0, hi.1); } }
    }
    println!("M={} C={} N={} g={} k={} delta={}/{} speeds={} components={} outside_allowed_balls={} max_b_seen={} max(M b N g^k |theta|)={}/{}", m, cc, n, g, k, dp, dq, sp.len(), lv.len(), bad, maxb, maxratio.0, maxratio.1);
}

// polymorphism lemma brute force. args: k W [dropanti 0/1] [dropsq 0/1] [allowEven 0/1]
fn poly(a: &Vec<String>) {
    let k: usize = a[0].parse().unwrap(); let w: i32 = a[1].parse().unwrap();
    let dropanti = a.len() > 2 && a[2] == "1"; let dropsq = a.len() > 3 && a[3] == "1"; let even = a.len() > 4 && a[4] == "1";
    let np = 1usize << k;
    let vals: Vec<i32> = (-w..=w).filter(|x| even || x % 2 != 0).collect();
    let mut f = vec![i32::MIN; np];
    let mut total = 0u64; let mut nonlinear = 0u64;
    // relation instances
    let mut rels: Vec<[usize; 4]> = vec![];
    for s in 0..np { for i in 0..k { for j in 0..k { if i < j { rels.push([s, s ^ (1 << i) ^ (1 << j), s ^ (1 << i), s ^ (1 << j)]); } } } }
    // order: assign points 0..np in order (antipode set when assigning s if dropanti false)
    fn rec(idx: usize, np: usize, k: usize, vals: &Vec<i32>, f: &mut Vec<i32>, rels: &Vec<[usize; 4]>, dropanti: bool, dropsq: bool, total: &mut u64, nonlin: &mut u64) {
        if idx == np {
            *total += 1;
            // linearity check: alpha_j = (f(all+) - f(flip j))/2 evaluated at all-ones point
            let all = np - 1; // bits=1 means +1
            let mut al = vec![0i32; k]; for j in 0..k { al[j] = (f[all] - f[all ^ (1 << j)]) / 2; }
            let mut lin = true;
            for s in 0..np { let mut v = 0; for j in 0..k { v += if (s >> j) & 1 == 1 { al[j] } else { -al[j] }; } if v != f[s] { lin = false; break; } }
            if !lin { *nonlin += 1; }
            return;
        }
        if f[idx] != i32::MIN { rec(idx + 1, np, k, vals, f, rels, dropanti, dropsq, total, nonlin); return; }
        for &v in vals {
            f[idx] = v; let anti = (np - 1) ^ idx;
            let mut setanti = false;
            if !dropanti { if f[anti] == i32::MIN { f[anti] = -v; setanti = true; } }
            let mut ok = true;
            if !dropsq { for r in rels { let (a, b, c, d) = (f[r[0]], f[r[1]], f[r[2]], f[r[3]]); if a != i32::MIN && b != i32::MIN && c != i32::MIN && d != i32::MIN && a + b != c + d { ok = false; break; } } }
            if ok { rec(idx + 1, np, k, vals, f, rels, dropanti, dropsq, total, nonlin); }
            if setanti { f[anti] = i32::MIN; }
            f[idx] = i32::MIN;
        }
    }
    rec(0, np, k, &vals, &mut f, &rels, dropanti, dropsq, &mut total, &mut nonlinear);
    // predicted number of linear forms with sum alpha odd (or any if even allowed) and sum|alpha|<=W
    let mut pred = 0u64;
    let kk = k as u32; let r = w;
    let mut al = vec![-r; k];
    loop {
        let s: i32 = al.iter().sum(); let sa: i32 = al.iter().map(|x| x.abs()).sum();
        if sa <= w && (even || s % 2 != 0) { pred += 1; }
        let mut i = 0; while i < k { al[i] += 1; if al[i] > r { al[i] = -r; i += 1; } else { break; } }
        if i == k { break; }
    }
    let _ = kk;
    println!("k={} W={} dropanti={} dropsq={} allowEven={}: maps={} nonlinear={} predicted_linear={}", k, w, dropanti, dropsq, even, total, nonlinear, pred);
}

// ML(V) exactly via candidates t=n/(v_i+v_j)
fn ml_exact(v: &Vec<I>) -> Fr {
    let mut best: Fr = (0, 1);
    for i in 0..v.len() { for j in i..v.len() {
        let s = v[i] + v[j];
        for nn in 0..s {
            // value min_w ||n w / s||
            let mut mn: Fr = (1, 2);
            for &w in v {
                let r = mul(nn, w).rem_euclid(s); let d = r.min(s - r); // dist = d/s
                let x: Fr = (d, s);
                mn = fmin(mn, x);
                if le(mn, best) { break; }
            }
            if le(best, mn) { best = mn; }
        }
    } }
    best
}
fn reduce(f: Fr) -> Fr { let g = gcd(f.0, f.1); if g == 0 { f } else { (f.0 / g, f.1 / g) } }

fn amp(a: &Vec<String>) {
    // args: seed count maxspeed maxsize kmax
    let mut seed: u64 = a[0].parse().unwrap(); let count: usize = a[1].parse().unwrap(); let maxs: u64 = a[2].parse().unwrap(); let maxsz: u64 = a[3].parse().unwrap(); let kmax: u32 = a[4].parse().unwrap();
    let mut rnd = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
    let (mut ok, mut bad, mut capped, mut tested, mut equalcases) = (0, 0, 0, 0, 0); let mut nz_below = 0; let ctrl = a.len() > 5 && a[5] == "1";
    for _ in 0..count {
        let sz = 1 + rnd() % maxsz;
        let mut set = BTreeSet::new(); for _ in 0..sz { set.insert((1 + rnd() % maxs) as I); }
        let v: Vec<I> = set.into_iter().collect();
        let ml = reduce(ml_exact(&v));
        // cross-check ml with decider: feasible at ml, infeasible slightly above (ml + 1/(4*(max v)^2*den)) skipped: check feasible at ml only and decide at ml+1/big
        let (w, _, _) = decide(&v, ml.0, ml.1, 0);
        if w.is_none() { println!("ML cross-check FAILED for {:?} ml={}/{}", v, ml.0, ml.1); bad += 1; continue; }
        // mu = 1/2 - ml = (ml.1 - 2 ml.0)/(2 ml.1)
        let mu: Fr = (ml.1 - 2 * ml.0, 2 * ml.1);
        for k in 1..=kmax {
            let mut vk = BTreeSet::new(); for &x in &v { for i in 0..=k { vk.insert(x * 3i128.pow(i)); } }
            let vk: Vec<I> = vk.into_iter().collect();
            let mlk = reduce(ml_exact(&vk));
            tested += 1;
            let thr: Fr = (mul(mu.0, 3i128.pow(k)), mu.1); // 3^k mu
            let below = mul(thr.0, 4) < thr.1; // 3^k mu < 1/4
            if below {
                // expected 1/2 - 3^k mu
                let thr2: Fr = if ctrl { (mul(mu.0, 2i128.pow(k)), mu.1) } else { thr }; let exp: Fr = reduce((thr2.1 - 2 * thr2.0, 2 * thr2.1)); if mu.0 != 0 { nz_below += 1; }
                if mlk == exp { ok += 1; if mu.0 == 0 { equalcases += 1; } } else { bad += 1; println!("MISMATCH V={:?} k={} ml={}/{} mlk={}/{} expected={}/{}", v, k, ml.0, ml.1, mlk.0, mlk.1, exp.0, exp.1); }
            } else {
                capped += 1;
                if le(mlk, (1, 4)) { ok += 1; } else { bad += 1; println!("CAP VIOLATION V={:?} k={} mlk={}/{}", v, k, mlk.0, mlk.1); }
            }
        }
    }
    println!("amp: tested={} ok={} bad={} (capped-branch={}, mu=0 cases={}, mu>0 below-1/4 cases={}) control_2^k={}", tested, ok, bad, capped, equalcases, nz_below, ctrl);
}
