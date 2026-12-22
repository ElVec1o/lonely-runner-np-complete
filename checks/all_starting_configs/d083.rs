// d083.rs: exact tools. Integer arithmetic only in decisions (i128, checked where products can grow).
// modes: shifts2 MAXV | shifts3 MAXV | shifts4 MAXV | transfer NINST SEED | lift NINST SEED
use std::env;

fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let r = a % b; a = b; b = r; } a }
fn lcm(a: i128, b: i128) -> i128 { a / gcd(a, b) * b }
fn cm(a: i128, b: i128) -> i128 { a.checked_mul(b).expect("OVERFLOW") }

// ---------- f(s) = max_t min_k || t v_k + s_k ||, s_k = a_k/den. Returns numerator over den*W, W = lcm(v_i+v_j).
// A local maximum of the min has an increasing and a decreasing active runner: p_i + p_j = 0 mod 1 (i<=j),
// so t = (m - s_i - s_j)/(v_i+v_j).
fn wlcm(v: &[i128]) -> i128 { let mut w = 1; for i in 0..v.len() { for j in i..v.len() { w = lcm(w, v[i] + v[j]); } } w }
fn fshift(v: &[i128], a: &[i128], den: i128, w_all: i128) -> i128 {
    let n = v.len(); let md = cm(den, w_all); let mut best: i128 = -1;
    for i in 0..n { for j in i..n {
        let w = v[i] + v[j]; let sc = w_all / w;
        for m in 0..w {
            let tau = cm(m, den) - a[i] - a[j]; // t = tau/(den*w)
            let mut mn = i128::MAX;
            for k in 0..n {
                let r = (cm(cm(v[k], tau), sc) + cm(a[k], w_all)).rem_euclid(md);
                let d = if r < md - r { r } else { md - r };
                if d < mn { mn = d; if mn <= best { break; } }
            }
            if mn > best { best = mn; }
        }
    } }
    best
}
// simplest rational in [lo,hi] (Stern-Brocot)
fn simplest(lo: f64, hi: f64) -> (i128, i128) {
    let (mut a, mut b, mut c, mut d) = (0i128, 1i128, 1i128, 1i128);
    loop { let (p, q) = (a + c, b + d); let x = p as f64 / q as f64;
        if x < lo { a = p; b = q; } else if x > hi { c = p; d = q; } else { return (p, q); }
        if q > 1_000_000_000 { return (p, q); } }
}
// branch and bound over s_2..s_n in [0,1)^(n-1), s_1 = 0. f is 1-Lipschitz in sup norm.
// returns (lb, ub, best cell centre as f64s, levels reached, cells at end)
fn bnb(v: &[i128], maxlev: u32, cap: usize) -> (f64, f64, Vec<f64>, u32, usize) {
    let n = v.len(); let d = n - 1; let w_all = wlcm(v); let d0: i128 = 8;
    let mut cells: Vec<Vec<i128>> = vec![vec![]];
    for _ in 0..d { let mut nx = Vec::new(); for c in &cells { for x in 0..d0 { let mut c2 = c.clone(); c2.push(x); nx.push(c2); } } cells = nx; }
    let mut ub = 1.0f64; let mut bestc = vec![0.0; d]; let mut lev = 0u32; let mut lb = 0.0f64;
    loop {
        let side = d0 << lev; let den = 2 * side; // centre = (2 idx+1)/den, half side = 1/den
        let mut vals = Vec::with_capacity(cells.len());
        for c in &cells {
            let mut a = vec![0i128; n]; for k in 0..d { a[k + 1] = 2 * c[k] + 1; }
            let f = fshift(v, &a, den, w_all) as f64 / (den as f64 * w_all as f64);
            if f < ub { ub = f; for k in 0..d { bestc[k] = (2 * c[k] + 1) as f64 / den as f64; } }
            vals.push(f);
        }
        let hh = 1.0 / den as f64;
        let mut kept = Vec::new(); lb = f64::MAX;
        for (c, f) in cells.iter().zip(vals.iter()) { if f - hh <= ub + 1e-12 { kept.push(c.clone()); if f - hh < lb { lb = f - hh; } } }
        lb -= 1e-12;
        if lev >= maxlev || kept.len() * (1 << d) > cap { return (lb, ub, bestc, lev, kept.len()); }
        let mut nx = Vec::with_capacity(kept.len() << d);
        for c in &kept { for mask in 0..(1usize << d) { let mut c2 = Vec::with_capacity(d); for k in 0..d { c2.push(2 * c[k] + ((mask >> k) & 1) as i128); } nx.push(c2); } }
        cells = nx; lev += 1;
    }
}
fn ml_unshifted(v: &[i128]) -> (i128, i128) { let w = wlcm(v); let a = vec![0i128; v.len()]; let f = fshift(v, &a, 1, w); let g = gcd(f, w); (f / g, w / g) }
fn report(v: &[i128], maxlev: u32, cap: usize) {
    let n = v.len();
    let (lb, ub, _c, lev, nc) = bnb(v, maxlev, cap);
    let (p, q) = simplest(lb, ub);
    // exact witness: search rational grids D in {q,2q,3q,4q,6q} for a shift with f(s) = p/q exactly
    let w = wlcm(v); let d = n - 1; let mut wit: Option<(i128, Vec<i128>)> = None;
    let lim: i128 = if n == 3 { 420 } else if n == 4 { 56 } else { 20 };
    'outer: for mult in [1i128, 2, 3, 4, 6] { let dd = q * mult; if dd > lim { continue; }
        let tot = (dd as usize).pow(d as u32);
        for idx in 0..tot { let mut a = vec![0i128; n]; let mut x = idx; for k in 0..d { a[k + 1] = (x % dd as usize) as i128; x /= dd as usize; }
            let f = fshift(v, &a, dd, w); if cm(f, q) == cm(p, cm(dd, w)) { wit = Some((dd, a)); break 'outer; } } }
    let (rs, ubtag) = match &wit { Some((dd, a)) => (format!("s={:?}/{}", &a[1..], dd), "UB=r EXACT"), None => (String::from("none found"), "no exact witness") };
    let (mp, mq) = ml_unshifted(v);
    let sum: i128 = v.iter().sum();
    let mut pb = (1i128, 2i128); // pair bound 1/2 - g/(2(a+b)) = (a+b-g)/(2(a+b))
    for i in 0..n { for j in i + 1..n { let g = gcd(v[i], v[j]); let (x, y) = (v[i] + v[j] - g, 2 * (v[i] + v[j])); if x * pb.1 < pb.0 * y { pb = (x, y); } } }
    let g2 = gcd(pb.0, pb.1); pb = (pb.0 / g2, pb.1 / g2);
    let vb = 0.5 - 0.5 * (1.0 / sum as f64).powf(1.0 / (n as f64 - 1.0));
    let tag_ml = if p * mq == mp * q { "=ML" } else { "<ML" };
    let tag_pb = if p * pb.1 == pb.0 * q { "=PAIR" } else { "" };
    let tag_s = if p * (n as i128 + 1) < q { "<1/(n+1)" } else if p * (n as i128 + 1) == q { "=1/(n+1)" } else { "" };
    println!("V={:?} sum={} | MLall in [{:.9},{:.9}] ~ {}/{} | witness {} {} | ML={}/{} {} | pair={}/{} {} | vol={:.6} | {} | lev={} cells={}",
        v, sum, lb, ub, p, q, rs, ubtag, mp, mq, tag_ml, pb.0, pb.1, tag_pb, vb, tag_s, lev, nc);
}
fn tuples(n: usize, maxv: i128, start: i128, cur: &mut Vec<i128>, out: &mut Vec<Vec<i128>>) {
    if cur.len() == n { let mut g = 0; for x in cur.iter() { g = gcd(g, *x); } if g == 1 { out.push(cur.clone()); } return; }
    for x in start..=maxv { cur.push(x); tuples(n, maxv, x + 1, cur, out); cur.pop(); }
}

// ---------- exact ML(V) as a fraction (max over t = m/(v_i+v_j)), compare with threshold
fn ml_exact(v: &[i128]) -> (i128, i128) {
    let n = v.len(); let (mut bn, mut bd) = (0i128, 1i128);
    for i in 0..n { for j in i..n { let w = v[i] + v[j];
        for m in 1..w { let mut mn = i128::MAX;
            for k in 0..n { let r = cm(v[k] % w, m) % w; let d = if r < w - r { r } else { w - r }; if d < mn { mn = d; if cm(mn, bd) <= cm(bn, w) { break; } } }
            if cm(mn, bd) > cm(bn, w) { bn = mn; bd = w; } } } }
    (bn, bd)
}
// exists y in [0,1): || c y - 1/2 || <= rn_c/rd_c for all c ?  (closed set; if non-empty some left endpoint (k+1/2-rho)/c is in it)
fn exists_y(cs: &[i128], rn: &[i128], rd: &[i128]) -> bool {
    let m = cs.len();
    for i in 0..m { for k in 0..cs[i] {
        // y = ((2k+1) rd_i - 2 rn_i) / (2 rd_i c_i)
        let yn = (2 * k + 1) * rd[i] - 2 * rn[i]; let yd = 2 * rd[i] * cs[i];
        let mut ok = true;
        for j in 0..m {
            // || c_j y - 1/2 || = || (2 c_j yn - yd) / (2 yd) ||
            let md = 2 * yd; let r = (cm(2 * cs[j], yn) - yd).rem_euclid(md); let d = if r < md - r { r } else { md - r };
            if cm(d, rd[j]) > cm(rn[j], md) { ok = false; break; }
        }
        if ok { return true; }
    } }
    false
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn range(&mut self, lo: i128, hi: i128) -> i128 { lo + (self.next() % ((hi - lo + 1) as u64)) as i128 } }

fn transfer(ninst: usize, seed: u64) {
    let mut rng = Rng(seed);
    let mut pat = [0usize; 8]; let mut viol = 0usize; let mut c_noanchor = 0usize; let mut c_fac1 = 0usize; let mut c_noshift = 0usize; let mut done = 0usize;
    while done < ninst {
        let nb = rng.range(1, 2) as usize; // extra bases
        let l = rng.range(1, 7); let kl = rng.range(2, 3);
        let mut cs = vec![l]; let mut ks = vec![kl];
        for _ in 0..nb { let c = rng.range(1, 12); if cs.contains(&c) { continue; } cs.push(c); ks.push(rng.range(1, 2)); }
        let q = 2 * l * rng.range(1, 3);
        let qe = rng.range(9, 40); let pe = rng.range(1, (qe - 1) / 8); // eps' = pe/qe < 1/8
        if pe * 8 >= qe || pe < 1 { continue; }
        // V' = {Q L} u {Q c 3^j + 1}
        let mut vp = vec![q * l]; let mut vna = vec![]; let mut vns = vec![q * l];
        for (c, k) in cs.iter().zip(ks.iter()) { let mut p3 = 1; for _ in 0..=*k { vp.push(q * c * p3 + 1); vna.push(q * c * p3 + 1); if !vns.contains(&(q * c * p3)) { vns.push(q * c * p3); } p3 *= 3; } }
        let thr = |v: &[i128]| -> bool { let (a, b) = ml_exact(v); cm(cm(a, 2), qe) >= cm(b, qe - 2 * pe) }; // ML >= 1/2 - pe/qe
        let g = thr(&vp);
        // E2: tol (2 + 3^(1-kl)) eps'/3^kc = (2*3^(kl-1)+1) pe / (3^(kl-1) 3^kc qe)
        let p3 = |k: i128| -> i128 { let mut x = 1; for _ in 0..k { x *= 3; } x };
        let rn2: Vec<i128> = ks.iter().map(|_| (2 * p3(kl - 1) + 1) * pe).collect();
        let rd2: Vec<i128> = ks.iter().map(|k| p3(kl - 1) * p3(*k) * qe).collect();
        let e2 = exists_y(&cs, &rn2, &rd2);
        // E1: tol (eps' - 1/Q)/3^kc = (pe Q - qe)/(qe Q 3^kc)
        let e1 = if pe * q - qe <= 0 { false } else { let rn1: Vec<i128> = ks.iter().map(|_| pe * q - qe).collect(); let rd1: Vec<i128> = ks.iter().map(|k| qe * q * p3(*k)).collect(); exists_y(&cs, &rn1, &rd1) };
        pat[(e1 as usize) * 4 + (g as usize) * 2 + (e2 as usize)] += 1;
        if (e1 && !g) || (g && !e2) { viol += 1; println!("VIOLATION cs={:?} ks={:?} Q={} eps'={}/{} e1={} g={} e2={}", cs, ks, q, pe, qe, e1, g, e2); }
        // control 1: no anchor -> all speeds odd, ML = 1/2, so "G => E2" must fail whenever E2 is false
        if thr(&vna) && !e2 { c_noanchor += 1; }
        // control 2: factor 1 instead of 2+3^(1-kl) in E2
        let rn3: Vec<i128> = ks.iter().map(|_| pe).collect(); let rd3: Vec<i128> = ks.iter().map(|k| p3(*k) * qe).collect();
        if g && !exists_y(&cs, &rn3, &rd3) { c_fac1 += 1; }
        // control 3: no shift (speeds Q c 3^j, not coprime): G' vs G differ?
        if thr(&vns) != g { c_noshift += 1; }
        done += 1;
    }
    println!("transfer: {} instances; patterns (E1,G,E2): 000={} 001={} 011={} 111={} | 010={} 100={} 101={} 110={}", ninst, pat[0], pat[1], pat[3], pat[7], pat[2], pat[4], pat[5], pat[6]);
    println!("transfer: VIOLATIONS of E1=>G=>E2: {}", viol);
    println!("control no-anchor (G true with E2 false; must be >0): {}", c_noanchor);
    println!("control factor-1 tolerance (G true, no y at tolerance eps'/3^k; >0 means the factor 2 cannot be replaced by 1): {}", c_fac1);
    println!("info: instances where dropping the shift (+1) changes the answer: {}", c_noshift);
}
fn lift(ninst: usize, seed: u64) {
    let mut rng = Rng(seed); let (mut bad, mut cbad) = (0usize, 0usize);
    for _ in 0..ninst {
        let n = rng.range(2, 5) as usize; let mut a: Vec<i128> = Vec::new();
        while a.len() < n { let x = rng.range(1, 40); if !a.contains(&x) { a.push(x); } }
        let ell = rng.range(1, 9);
        let mut d: i128 = 2 * ell; for i in 0..n { for j in i + 1..n { d = cm(d, (a[i] - a[j]).abs()); } }
        let q = cm(d, rng.range(1, 5));
        let mut sp: Vec<i128> = a.iter().map(|x| cm(q, *x) + 1).collect(); sp.push(cm(q, ell));
        let mut ok = true; for i in 0..sp.len() { for j in i + 1..sp.len() { if gcd(sp[i], sp[j]) != 1 { ok = false; } } }
        if !ok { bad += 1; println!("LIFT FAIL a={:?} ell={} Q={}", a, ell, q); }
        // control: a random even Q of comparable size, not a multiple of the differences
        let q2 = 2 * ell * rng.range(1, 50);
        let sp2: Vec<i128> = a.iter().map(|x| q2 * x + 1).collect(); let mut ok2 = true;
        for i in 0..n { for j in i + 1..n { if gcd(sp2[i], sp2[j]) != 1 { ok2 = false; } } }
        if !ok2 { cbad += 1; }
    }
    println!("lift: {} instances, failures (must be 0): {}; control with unrelated Q, non-coprime (must be >0): {}", ninst, bad, cbad);
}
fn main() {
    let args: Vec<String> = env::args().collect();
    match args[1].as_str() {
        "shifts2" => { let mx: i128 = args[2].parse().unwrap(); let (mut ok, mut tot, mut ctl) = (0, 0, 0);
            for a in 1..=mx { for b in a..=mx { let v = vec![a, b]; let (lb, ub, _, _, _) = bnb(&v, 22, 4000); let g = gcd(a, b);
                let fm = 0.5 - g as f64 / (2.0 * (a + b) as f64); let fm_ctl = 0.5 - 1.0 / (2.0 * (a + b) as f64);
                tot += 1; if lb - 1e-9 <= fm && fm <= ub + 1e-9 { ok += 1; } else { println!("MISMATCH {:?} [{},{}] formula {}", v, lb, ub, fm); }
                if g > 1 && !(lb - 1e-9 <= fm_ctl && fm_ctl <= ub + 1e-9) { ctl += 1; } } }
            println!("shifts2: pairs {} formula inside certified interval {}; control (gcd dropped) rejected on {} non-coprime pairs", tot, ok, ctl); }
        "shifts3" | "shifts4" => { let n = if args[1] == "shifts3" { 3 } else { 4 }; let mx: i128 = args[2].parse().unwrap();
            let mut out = Vec::new(); tuples(n, mx, 1, &mut Vec::new(), &mut out);
            let (ml, cap) = if n == 3 { (20, 60_000) } else { (12, 250_000) };
            for v in out { report(&v, ml, cap); } }
        "one" => { let v: Vec<i128> = args[2..].iter().map(|x| x.parse().unwrap()).collect(); let (ml, cap) = if v.len() <= 3 { (20, 400_000) } else if v.len() == 4 { (12, 1_500_000) } else { (8, 3_000_000) }; report(&v, ml, cap); }
        "transfer" => transfer(args[2].parse().unwrap(), args[3].parse().unwrap()),
        "lift" => lift(args[2].parse().unwrap(), args[3].parse().unwrap()),
        _ => println!("unknown mode"),
    }
}
