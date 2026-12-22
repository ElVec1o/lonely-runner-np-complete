// hostile review code. Exact i128 (overflow checks ON). No floats in any decision; floats only in display.
use std::cmp::Ordering;
use std::env;

type I = i128;

fn gcd(mut a: I, mut b: I) -> I {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}
#[derive(Clone, Copy, Debug)]
struct Fr {
    n: I,
    d: I,
}
fn fr(n: I, d: I) -> Fr {
    let g = gcd(n, d);
    let g = if g == 0 { 1 } else { g };
    let (mut n, mut d) = (n / g, d / g);
    if d < 0 {
        n = -n;
        d = -d;
    }
    Fr { n, d }
}
fn fcmp(a: Fr, b: Fr) -> Ordering {
    (a.n * b.d).cmp(&(b.n * a.d))
}
fn fle(a: Fr, b: Fr) -> bool {
    fcmp(a, b) != Ordering::Greater
}
fn fsub(a: Fr, b: Fr) -> Fr {
    fr(a.n * b.d - b.n * a.d, a.d * b.d)
}
fn fadd(a: Fr, b: Fr) -> Fr {
    fr(a.n * b.d + b.n * a.d, a.d * b.d)
}
fn fmax(a: Fr, b: Fr) -> Fr {
    if fle(a, b) {
        b
    } else {
        a
    }
}
fn fmt(f: Fr) -> String {
    format!("{}/{} (~{:.6})", f.n, f.d, f.n as f64 / f.d as f64)
}
fn dnum(x: I, den: I) -> I {
    let r = x.rem_euclid(den);
    r.min(den - r)
}
fn primes_upto(n: usize) -> Vec<I> {
    let mut s = vec![true; n + 1];
    let mut v = vec![];
    for i in 2..=n {
        if s[i] {
            v.push(i as I);
            let mut j = i * i;
            while j <= n {
                s[j] = false;
                j += i;
            }
        }
    }
    v
}
fn parse_list(s: &str) -> Vec<I> {
    s.split(',').filter(|x| !x.is_empty()).map(|x| x.trim().parse::<I>().unwrap()).collect()
}
fn pa(args: &[String], i: usize) -> I {
    args[i].parse::<I>().unwrap()
}
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}
fn pairwise_coprime(v: &[I]) -> bool {
    for i in 0..v.len() {
        for j in i + 1..v.len() {
            if gcd(v[i], v[j]) != 1 {
                return false;
            }
        }
    }
    true
}

// ---------- ML deciders ----------
// ML(V) >= a/b ?  contact-time brute force: left end of any feasible component is (k+delta)/v_i.
fn mlge(v: &[I], a: I, b: I) -> bool {
    for &vi in v {
        let den = vi * b;
        'k: for k in 0..vi {
            let nn = k * b + a;
            for &w in v {
                if dnum(w * nn, den) * b < a * den {
                    continue 'k;
                }
            }
            return true;
        }
    }
    false
}
// exact ML(V): max over candidate times where two runners are equidistant, or a peak.
fn ml_exact(v: &[I]) -> Fr {
    let n = v.len();
    let mut best = fr(0, 1);
    let mut consider = |x: I, den: I, best: &mut Fr| {
        let mut mn = I::MAX;
        for &w in v {
            let d = dnum(w * x, den);
            if d < mn {
                mn = d;
            }
            if mn * best.d <= best.n * den {
                return;
            }
        }
        *best = fr(mn, den);
    };
    for i in 0..n {
        let den = 2 * v[i];
        let mut x = 1;
        while x < den {
            consider(x, den, &mut best);
            x += 2;
        }
        for j in i + 1..n {
            let d1 = (v[i] - v[j]).abs();
            if d1 > 0 {
                for x in 0..d1 {
                    consider(x, d1, &mut best);
                }
            }
            let d2 = v[i] + v[j];
            for x in 0..d2 {
                consider(x, d2, &mut best);
            }
        }
    }
    best
}

// ---------- P2 : two independent exact methods ----------
// Method 1: test every breakpoint (k+-delta)/p of every constraint, and the tent peaks; max ||m t|| over allowed.
fn p2_breakpoints(a: I, b: I, m: I, p: &[I]) -> Fr {
    let mut best = fr(0, 1);
    for &pp in p {
        let den = pp * b;
        for k in 0..pp {
            for &nn in &[k * b + a, (k + 1) * b - a] {
                let mut ok = true;
                for &q in p {
                    if dnum(q * nn, den) * b < a * den {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    let x = dnum(m * nn, den);
                    best = fmax(best, fr(x, den));
                }
            }
        }
    }
    for j in 0..m {
        let nn = 2 * j + 1;
        let den = 2 * m;
        let mut ok = true;
        for &q in p {
            if dnum(q * nn, den) * b < a * den {
                ok = false;
                break;
            }
        }
        if ok {
            best = fmax(best, fr(1, 2));
        }
    }
    best
}
// Method 2: exact rational interval refinement (two-pointer intersection), then max ||m t|| over components.
type Iv = ((I, I), (I, I)); // (lo_n, lo_d), (hi_n, hi_d), unreduced
fn lt(x: (I, I), y: (I, I)) -> bool {
    x.0 * y.1 < y.0 * x.1
}
fn le2(x: (I, I), y: (I, I)) -> bool {
    x.0 * y.1 <= y.0 * x.1
}
fn ivs_for(a: I, b: I, p: I) -> Vec<Iv> {
    let den = p * b;
    (0..p).map(|k| ((k * b + a, den), ((k + 1) * b - a, den))).collect()
}
fn intersect(x: &[Iv], y: &[Iv]) -> Vec<Iv> {
    let (mut i, mut j) = (0, 0);
    let mut out = vec![];
    while i < x.len() && j < y.len() {
        let lo = if lt(x[i].0, y[j].0) { y[j].0 } else { x[i].0 };
        let hi = if lt(x[i].1, y[j].1) { x[i].1 } else { y[j].1 };
        if le2(lo, hi) {
            out.push((lo, hi));
        }
        if lt(x[i].1, y[j].1) {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}
fn eta_of_list(l: &[Iv], m: I) -> Fr {
    let mut best = fr(0, 1);
    for &(lo, hi) in l {
        for e in [lo, hi] {
            best = fmax(best, fr(dnum(m * e.0, e.1), e.1));
        }
        // peak inside?
        let c = (2 * m * lo.0 + lo.1 - 1).div_euclid(lo.1); // ceil(2m*lo)
        let w = if c % 2 == 1 { c } else { c + 1 };
        if w * hi.1 <= 2 * m * hi.0 {
            best = fmax(best, fr(1, 2));
        }
    }
    best
}
fn p2_intervals(a: I, b: I, m: I, p: &[I]) -> (Fr, usize) {
    let mut cur: Vec<Iv> = vec![((0, 1), (1, 1))];
    let mut maxlen = 1;
    for &pp in p {
        cur = intersect(&cur, &ivs_for(a, b, pp));
        maxlen = maxlen.max(cur.len());
    }
    (eta_of_list(&cur, m), maxlen)
}

fn fl_ratio(nn: I, nd: I) -> I {
    nd / nn
}
fn lcm_upto(k: I) -> I {
    let mut l = 1;
    for i in 1..=k {
        l = l / gcd(l, i) * i;
    }
    l
}
fn p1_ok(p: I, r: I, m: I, yn: I, yd: I) -> bool {
    // ||p r / m|| > yn/yd  strictly
    dnum(p * r, m) * yd > yn * m
}

fn cmd_cert(args: &[String]) {
    let (yn, yd, nn, nd, m, r) = (pa(args, 0), pa(args, 1), pa(args, 2), pa(args, 3), pa(args, 4), pa(args, 5));
    let p = parse_list(&args[6]);
    println!("CERT dY={}/{} dN={}/{} m={} r={} |P|={} maxP={}", yn, yd, nn, nd, m, r, p.len(), p.iter().max().unwrap());
    println!(" pairwise_coprime={} none_div_by_m={} m_prime={}", pairwise_coprime(&p), p.iter().all(|x| x % m != 0), (2..m).all(|d| m % d != 0));
    let mut minmargin = fr(1, 1);
    let mut p1 = true;
    for &x in &p {
        let d = fr(dnum(x * r, m), m);
        if !p1_ok(x, r, m, yn, yd) {
            p1 = false;
        }
        let marg = fsub(d, fr(yn, yd));
        if fle(marg, minmargin) {
            minmargin = marg;
        }
    }
    println!(" P1(strict)={} min margin ||pr/m||-dY = {}", p1, fmt(minmargin));
    let e1 = p2_breakpoints(nn, nd, m, &p);
    let (e2, ml) = p2_intervals(nn, nd, m, &p);
    println!(" P2: m*eta* (breakpoint method) = {}", fmt(e1));
    println!(" P2: m*eta* (interval method)   = {}  (max live intervals {})", fmt(e2), ml);
    println!(" methods agree = {}", fcmp(e1, e2) == Ordering::Equal);
    // zeta_max over K
    let d = fr(nn, nd);
    let mut zmax = fr(0, 1);
    for k in 1..60 {
        let t1 = fsub(fr(1, 1), fr(k + 1, 1).mul_by(d));
        let t2 = fsub(d, fr(1, k + 3));
        let mn = if fle(t1, t2) { t1 } else { t2 };
        zmax = fmax(zmax, mn);
    }
    println!(" zeta_max(dN)={}   m*eta* < zeta_max: {}", fmt(zmax), fcmp(e1, zmax) == Ordering::Less);
    // K achieving, m > K+2 ?
    let mut bestk = 0;
    let mut bestv = fr(-1, 1);
    for k in 1..60 {
        let t1 = fsub(fr(1, 1), fr(k + 1, 1).mul_by(d));
        let t2 = fsub(d, fr(1, k + 3));
        let mn = if fle(t1, t2) { t1 } else { t2 };
        if fcmp(mn, bestv) == Ordering::Greater {
            bestv = mn;
            bestk = k;
        }
    }
    println!(" best K={} (g=K+2={}) m>g: {}", bestk, bestk + 2, m > bestk + 2);
    // controls
    println!(" controls (must be worse / fail):");
    let big = p.iter().cloned().max().unwrap();
    let q: Vec<I> = p.iter().cloned().filter(|&x| x != big).collect();
    if !q.is_empty() {
        println!("  drop largest ({}): m*eta* = {}", big, fmt(p2_breakpoints(nn, nd, m, &q)));
    }
    let smallest = p.iter().cloned().min().unwrap();
    let q: Vec<I> = p.iter().cloned().filter(|&x| x != smallest).collect();
    if !q.is_empty() {
        println!("  drop smallest/E ({}): m*eta* = {}", smallest, fmt(p2_breakpoints(nn, nd, m, &q)));
    }
    let q: Vec<I> = p.iter().cloned().filter(|&x| x > 3 * (fl_ratio(nn, nd).max(1))).collect();
    if !q.is_empty() && q.len() < p.len() {
        println!("  drop all small elements (<=3/dN): m*eta* = {}", fmt(p2_breakpoints(nn, nd, m, &q)));
    }
    let r0 = 0;
    println!("  wrong r=0: P1 holds = {}", p.iter().all(|&x| p1_ok(x, r0, m, yn, yd)));
    println!("  wrong r=m-1... P1 holds (r=1) = {}", p.iter().all(|&x| p1_ok(x, 1, m, yn, yd)));
}
impl Fr {
    fn mul_by(self, o: Fr) -> Fr {
        fr(self.n * o.n, self.d * o.d)
    }
}

// reconstruct: E then primes > max(m,E) passing P1, in increasing order; stop when m*eta* <= target
fn cmd_recon(args: &[String]) {
    let (yn, yd, nn, nd, m, r) = (pa(args, 0), pa(args, 1), pa(args, 2), pa(args, 3), pa(args, 4), pa(args, 5));
    let (tn, td) = (pa(args, 6), pa(args, 7));
    let bound = pa(args, 8) as usize;
    let l = lcm_upto(fl_ratio(nn, nd).max(1));
    let mut e = l;
    while !p1_ok(e, r, m, yn, yd) || e % m == 0 {
        e += l;
    }
    let mut p = vec![e];
    let mut cur: Vec<Iv> = intersect(&vec![((0, 1), (1, 1))], &ivs_for(nn, nd, e));
    let target = fr(tn, td);
    let mut eta = eta_of_list(&cur, m);
    let pr = primes_upto(bound);
    let mut idx = 0;
    while fcmp(eta, target) == Ordering::Greater {
        // next prime
        while idx < pr.len() && !(pr[idx] > m.max(e) && p1_ok(pr[idx], r, m, yn, yd)) {
            idx += 1;
        }
        if idx >= pr.len() {
            println!("RECON FAILED within bound; |P|={} eta={}", p.len(), fmt(eta));
            return;
        }
        let q = pr[idx];
        idx += 1;
        p.push(q);
        cur = intersect(&cur, &ivs_for(nn, nd, q));
        eta = eta_of_list(&cur, m);
    }
    println!("RECON dY={}/{} dN={}/{} m={} r={} E={} |P|={} maxP={} m*eta*={}", yn, yd, nn, nd, m, r, e, p.len(), p.iter().max().unwrap(), fmt(eta));
    let s: Vec<String> = p.iter().map(|x| x.to_string()).collect();
    println!("P={}", s.join(","));
    let e1 = p2_breakpoints(nn, nd, m, &p);
    println!(" cross-check breakpoint method = {}  equal={} coprime={}", fmt(e1), fcmp(e1, eta) == Ordering::Equal, pairwise_coprime(&p));
}

// ---------- lifted instances ----------
fn lift(a: &[I], p: &[I], q: I, m: I) -> Vec<I> {
    let mut v: Vec<I> = p.to_vec();
    for &x in a {
        v.push(q * x + m);
    }
    v
}
fn find_q(a: &[I], p: &[I], m: I, start: I, e: I) -> Option<(I, Vec<I>)> {
    let mut q = start.max(2);
    for _ in 0..400000 {
        if q % m != 0 {
            let v = lift_e(a, p, q, e);
            if pairwise_coprime(&v) {
                return Some((q, v));
            }
        }
        q += 1;
    }
    None
}
fn lift_e(a: &[I], p: &[I], q: I, e: I) -> Vec<I> {
    let mut v: Vec<I> = p.to_vec();
    for &x in a {
        v.push(q * x + e);
    }
    v
}

fn cmd_ttest(args: &[String]) {
    let (yn, yd, nn, nd, m, r) = (pa(args, 0), pa(args, 1), pa(args, 2), pa(args, 3), pa(args, 4), pa(args, 5));
    let p = parse_list(&args[6]);
    let amax = pa(args, 7);
    let count = pa(args, 8) as usize;
    let mut rng = Rng(pa(args, 9) as u64 | 1);
    let maxsize: usize = if args.len() > 10 { pa(args, 10) as usize } else { 6 };
    let dy = fr(yn, yd);
    let dn = fr(nn, nd);
    let (eta_m, _) = p2_intervals(nn, nd, m, &p);
    let maxp = *p.iter().max().unwrap();
    println!("TTEST dY={} dN={} m={} r={} P={:?} m*eta*={}", fmt(dy), fmt(dn), m, r, p, fmt(eta_m));
    assert!(pairwise_coprime(&p));
    let mut st = [0usize; 24];
    // 0 inst,1 skipped(Q too large),2 yes_premise,3 compl_viol,4 sound_checks,5 sound_viol,6 base_no,7 Qs tested,8 noP flips,9 e1 flips,
    // 10 dropLargest flips,11 compl_viol with small Q (control, premise held),12 coprime fail count(main),13 ML(V)>=dN with ML(A)<dN (slack used),14 nonyes-nonno
    let pmax_margin = p.iter().map(|&x| fsub(fr(dnum(x * r, m), m), dy)).fold(fr(1, 1), |a, b| if fle(b, a) { b } else { a });
    let largest = maxp;
    let pdrop: Vec<I> = p.iter().cloned().filter(|&x| x != largest).collect();
    for _ in 0..count {
        let sz = 1 + rng.below(maxsize as u64) as usize;
        let mut a: Vec<I> = vec![];
        let oddonly = rng.below(2) == 0;
        let dense = args.len() > 11 && rng.below(2) == 0;
        let amax_eff: I = if dense { (sz as I + 3).min(amax) } else { amax };
        let mut tries = 0;
        while a.len() < sz && tries < 100 {
            tries += 1;
            let mut x = 1 + rng.below(amax_eff as u64) as I;
            if oddonly && x % 2 == 0 && !a.is_empty() && rng.below(3) != 0 {
                x += 1;
            }
            if x % m == 0 || a.contains(&x) {
                continue;
            }
            a.push(x);
        }
        a.sort();
        st[0] += 1;
        let ml_a = ml_exact(&a);
        let mu = fsub(ml_a, dy);
        let yes = fcmp(ml_a, dy) == Ordering::Greater;
        // bound on Q
        let mut qb: I = maxp + 1;
        if yes {
            let t1 = (m * mu.d + 2 * mu.n - 1) / (2 * mu.n); // ceil(m/(2 mu))
            qb = qb.max(t1);
            let t2 = {
                // max_p p/(2 (||pr/m|| - dY))
                let mut mx: I = 0;
                for &x in &p {
                    let g = fsub(fr(dnum(x * r, m), m), dy);
                    let c = (x * g.d + 2 * g.n - 1) / (2 * g.n);
                    mx = mx.max(c);
                }
                mx
            };
            qb = qb.max(t2);
        }
        let _ = pmax_margin;
        if qb > 450000 {
            st[1] += 1;
            continue;
        }
        let mut qstarts = vec![qb, qb + 1 + rng.below(50) as I, 2 * qb + 7, 5 * qb + 13];
        if !yes {
            qstarts.push(maxp + 1);
        }
        let base_no = fcmp(fadd(ml_a, eta_m), dn) == Ordering::Less; // ML(A) < dN - m*eta
        if yes {
            st[2] += 1;
        }
        if base_no {
            st[6] += 1;
        }
        for (qi, &qs) in qstarts.iter().enumerate() {
            let (q, v) = match find_q(&a, &p, m, qs, m) {
                Some(x) => x,
                None => {
                    st[12] += 1;
                    continue;
                }
            };
            assert!(pairwise_coprime(&v));
            st[7] += 1;
            if yes && qi < 4 {
                // completeness: bound satisfied (qs>=qb)
                if !mlge(&v, yn, yd) {
                    st[3] += 1;
                    println!("  COMPLETENESS VIOLATION A={:?} Q={} ML(A)={}", a, q, fmt(ml_a));
                }
            }
            let ge = mlge(&v, nn, nd);
            if ge {
                st[4] += 1;
                if fcmp(fadd(ml_a, eta_m), dn) == Ordering::Less {
                    st[5] += 1;
                    println!("  SOUNDNESS VIOLATION A={:?} Q={} ML(A)={}", a, q, fmt(ml_a));
                }
                if fcmp(ml_a, dn) == Ordering::Less {
                    st[13] += 1;
                }
            }
            if base_no && qi == 1 {
                // controls
                let v0: Vec<I> = a.iter().map(|&x| q * x + m).collect();
                if mlge(&v0, nn, nd) {
                    st[8] += 1;
                }
                if let Some((_, v1)) = find_q(&a, &p, m, qs, 1) {
                    if mlge(&v1, nn, nd) {
                        st[9] += 1;
                    }
                }
                let v2 = lift(&a, &pdrop, q, m);
                if mlge(&v2, nn, nd) {
                    st[10] += 1;
                }
            }
            if yes && qi == 4 {}
        }
        if yes && !base_no {
            // control: small Q (just above maxP) for completeness; informational
            if let Some((_, v)) = find_q(&a, &p, m, maxp + 1, m) {
                if !mlge(&v, yn, yd) {
                    st[11] += 1;
                }
            }
        }
    }
    println!(
        " instances={} skipped_bigQ={} yes_premise={} COMPLETENESS_VIOL={} | ML(V)>=dN cases={} SOUNDNESS_VIOL={} (slack-used cases ML(A)<dN: {}) | base_no={} | no_coprime_Q_found={} Qs_tested={}",
        st[0], st[1], st[2], st[3], st[4], st[5], st[13], st[6], st[12], st[7]
    );
    println!(
        " controls on base_no cases: dropP flips(ML(V0)>=dN)={} / {}; offset1 flips={} / {}; dropLargestP flips={} / {}; completeness fails with small Q (premise held)={} / {}",
        st[8], st[6], st[9], st[6], st[10], st[6], st[11], st[2]
    );
}

// ---------- lemma liftm exhaustive test ----------
fn cmd_liftm(args: &[String]) {
    let count = pa(args, 0) as usize;
    let mut rng = Rng(pa(args, 1) as u64 | 1);
    let pr = primes_upto(100);
    let ms = [3 as I, 5, 7, 11, 13];
    let mut tot = 0;
    let mut bad = 0;
    let mut ctrl = [0usize; 6]; // trials, fail: dropprime, m|Q, two multiples of m, offset 1 w/ odd Q
    let mut ctrln = [0usize; 6];
    for _ in 0..count {
        let m = ms[rng.below(5) as usize];
        let n = 2 + rng.below(5) as usize;
        let mut a: Vec<u128> = vec![];
        while a.len() < n {
            let x = 1 + rng.below(60) as u128;
            if x % (m as u128) == 0 || a.contains(&x) {
                continue;
            }
            a.push(x);
        }
        a.sort();
        // P: greedy pairwise coprime, none divisible by m
        let mut p: Vec<u128> = vec![];
        let np = 1 + rng.below(5) as usize;
        let mut tries = 0;
        while p.len() < np && tries < 200 {
            tries += 1;
            let x = 2 + rng.below(90) as u128;
            if x % (m as u128) == 0 || p.iter().any(|&y| gcd(x as I, y as I) != 1) {
                continue;
            }
            p.push(x);
        }
        // primes dividing prod diffs * prod P, excluding m
        let mut sset: Vec<u128> = vec![];
        for &l in &pr {
            let l = l as u128;
            if l == m as u128 {
                continue;
            }
            let mut div = false;
            for i in 0..a.len() {
                for j in i + 1..a.len() {
                    if (a[j] - a[i]) % l == 0 {
                        div = true;
                    }
                }
            }
            for &x in &p {
                if x % l == 0 {
                    div = true;
                }
            }
            if div {
                sset.push(l);
            }
        }
        let mut q: u128 = 1;
        let mut over = false;
        for &l in &sset {
            match q.checked_mul(l) {
                Some(z) => q = z,
                None => over = true,
            }
        }
        if over {
            continue;
        }
        let maxp = *p.iter().max().unwrap();
        while q <= maxp {
            q *= 2;
        }
        // q not divisible by m: sset excludes m, and 2 coprime to m (m odd)
        assert!(q % (m as u128) != 0);
        let build = |q: u128, e: u128, a: &Vec<u128>, p: &Vec<u128>| -> Option<Vec<u128>> {
            let mut v: Vec<u128> = p.clone();
            for &x in a {
                v.push(q.checked_mul(x)?.checked_add(e)?);
            }
            Some(v)
        };
        let cop = |v: &Vec<u128>| -> bool {
            for i in 0..v.len() {
                for j in i + 1..v.len() {
                    let (mut x, mut y) = (v[i], v[j]);
                    while y != 0 {
                        let t = x % y;
                        x = y;
                        y = t;
                    }
                    if x != 1 {
                        return false;
                    }
                }
            }
            true
        };
        let v = match build(q, m as u128, &a, &p) {
            Some(v) => v,
            None => continue,
        };
        tot += 1;
        if !cop(&v) {
            bad += 1;
            println!("LIFTM VIOLATION m={} A={:?} P={:?} Q={}", m, a, p, q);
        }
        // control 0: remove the largest prime of sset dividing some difference
        let mut dq = q;
        let mut removed = false;
        for &l in sset.iter().rev() {
            let divdiff = (0..a.len()).any(|i| (i + 1..a.len()).any(|j| (a[j] - a[i]) % l == 0));
            if divdiff {
                dq = q / l;
                removed = true;
                break;
            }
        }
        if removed && dq > maxp {
            // only a genuine control if l does not divide dq (prime removed entirely; q is squarefree*2^k so for l=2 may remain)
            if dq % (sset.iter().rev().find(|&&l| (0..a.len()).any(|i| (i + 1..a.len()).any(|j| (a[j] - a[i]) % l == 0))).unwrap().clone()) != 0 {
                if let Some(w) = build(dq, m as u128, &a, &p) {
                    ctrln[0] += 1;
                    if !cop(&w) {
                        ctrl[0] += 1;
                    }
                }
            }
        }
        // control 1: m | Q
        if let Some(w) = build(q * (m as u128), m as u128, &a, &p) {
            ctrln[1] += 1;
            if !cop(&w) {
                ctrl[1] += 1;
            }
        }
        // control 2: two elements of A divisible by m
        {
            let mut a2 = a.clone();
            a2.push(m as u128 * (1 + rng.below(4) as u128));
            a2.push(m as u128 * (5 + rng.below(4) as u128));
            if let Some(w) = build(q, m as u128, &a2, &p) {
                ctrln[2] += 1;
                if !cop(&w) {
                    ctrl[2] += 1;
                }
            }
        }
        // control 3: offset 1 with Q even-type (shared shift not an issue for coprimality): offset m replaced by m=gcd issue: use offset equal to a prime in P
        if let Some(w) = build(q, p[0], &a, &p) {
            ctrln[3] += 1;
            if !cop(&w) {
                ctrl[3] += 1;
            }
        }
        // control 4: P element divisible by m
        {
            let mut p2 = p.clone();
            p2.push(m as u128 * 7);
            if let Some(w) = build(q, m as u128, &a, &p2) {
                ctrln[4] += 1;
                if !cop(&w) {
                    ctrl[4] += 1;
                }
            }
        }
    }
    println!("LIFTM exhaustive: instances={} violations={}", tot, bad);
    println!(" controls (fail counts / trials): drop a difference-prime from Q: {}/{}; m|Q: {}/{}; two base elems divisible by m: {}/{}; offset a prime of P: {}/{}; P elem divisible by m: {}/{}", ctrl[0], ctrln[0], ctrl[1], ctrln[1], ctrl[2], ctrln[2], ctrl[3], ctrln[3], ctrl[4], ctrln[4]);
}

// ---------- ML_forall branch and bound ----------
fn f_eval(v: &[I], nvec: &[I], kbits: u32) -> Fr {
    // s_i = nvec[i] / D, D = 2^kbits (kbits>=1). returns max_t min_i || t v_i + s_i ||
    let dd: I = 1 << kbits;
    let n = v.len();
    let mut best = fr(0, 1);
    let eval = |x: I, den: I, best: &mut Fr| {
        let scale = den / dd;
        let mut mn = I::MAX;
        for w in 0..n {
            let d = dnum(v[w] * x + nvec[w] * scale, den);
            if d < mn {
                mn = d;
            }
            if mn * best.d <= best.n * den {
                return;
            }
        }
        *best = fr(mn, den);
    };
    for i in 0..n {
        // peak: v_i t + s_i = 1/2 + k
        let den = dd * v[i];
        for k in 0..v[i] {
            eval(dd / 2 - nvec[i] + k * dd, den, &mut best);
        }
        for j in i + 1..n {
            // (v_i - v_j) t = s_j - s_i
            let dv = v[i] - v[j];
            if dv != 0 {
                let d = dv.abs();
                let sg = if dv > 0 { 1 } else { -1 };
                for k in 0..d {
                    eval(sg * (nvec[j] - nvec[i] + k * dd), dd * d, &mut best);
                }
            }
            // (v_i + v_j) t = -(s_i + s_j)
            let d = v[i] + v[j];
            for k in 0..d {
                eval(-(nvec[i] + nvec[j]) + k * dd, dd * d, &mut best);
            }
        }
    }
    best
}

fn cmd_forall(args: &[String]) {
    let v = parse_list(&args[0]);
    let lmax = pa(args, 1) as u32;
    let cap = pa(args, 2) as usize;
    forall_core(&v, lmax, cap, true);
}
fn forall_core(v: &Vec<I>, lmax: u32, cap: usize, verbose: bool) -> (Fr, bool) {
    let v = v.clone();
    let n = v.len();
    let dim = n - 1;
    let tol = fr(1, 1 << lmax);
    let mut ub = f_eval(&v, &vec![0; n], 1);
    let ub0 = ub;
    if verbose { println!("FORALL v={:?} f(0)=ML={} Lmax={} dim={}", v, fmt(ub0), lmax, dim); }
    // stack of cells: (level l (cells have half-width 2^-(l+1)... we use depth d: center idx per dim at denominator 2^(d+1))
    // cell at depth d: s_j = (2 i_j + 1) / 2^(d+1), half width w = 1/2^(d+1)
    let mut stack: Vec<(u32, Vec<I>)> = vec![(0, vec![0; dim])];
    let mut nodes = 0usize;
    let mut leaf_lb: Option<Fr> = None;
    let mut truncated = false;
    while let Some((d, idx)) = stack.pop() {
        nodes += 1;
        if nodes > cap {
            truncated = true;
            break;
        }
        let kb = d + 1;
        let mut nvec = vec![0 as I; n];
        for j in 0..dim {
            nvec[j + 1] = 2 * idx[j] + 1;
        }
        let f = f_eval(&v, &nvec, kb);
        if fcmp(f, ub) == Ordering::Less {
            ub = f;
        }
        let w = fr(1, 1 << kb);
        let low = fsub(f, w);
        let thr = fsub(ub, tol);
        if fcmp(low, thr) != Ordering::Less {
            continue; // pruned: f(c)-w >= UB - tol
        }
        if kb >= lmax {
            leaf_lb = Some(match leaf_lb {
                None => low,
                Some(x) => {
                    if fle(x, low) {
                        x
                    } else {
                        low
                    }
                }
            });
            continue;
        }
        // split into 2^dim children
        for mask in 0..(1u32 << dim) {
            let mut c = vec![0 as I; dim];
            for j in 0..dim {
                c[j] = 2 * idx[j] + ((mask >> j) & 1) as I;
            }
            stack.push((d + 1, c));
        }
    }
    let lb = fsub(ub, tol);
    if verbose {
        if truncated {
            println!("  TRUNCATED at {} nodes; UB(min f over evaluated)={}; no certified LB", cap, fmt(ub));
        } else {
            println!("  nodes={} UB={}  certified LB = UB - 2^-{} = {}   (leaf min bound {})", nodes, fmt(ub), lmax, fmt(lb), leaf_lb.map(fmt).unwrap_or("none".into()));
        }
    }
    (ub, truncated)
}
fn cmd_relcheck(args: &[String]) {
    let count = pa(args, 0) as usize;
    let mut rng = Rng(pa(args, 1) as u64 | 1);
    let lmax = 9u32;
    let tol = fr(1, 1 << lmax);
    let (mut tot, mut viol, mut eq_checked, mut eq_bad, mut trunc) = (0, 0, 0, 0, 0);
    for _ in 0..count {
        let n = 2 + rng.below(2) as usize; // 2 or 3 speeds
        let mut v: Vec<I> = vec![];
        while v.len() < n {
            let x = 1 + rng.below(14) as I;
            if !v.contains(&x) {
                v.push(x);
            }
        }
        // shortest relation, entries in [-8,8]
        let mut best: Option<I> = None;
        let mut prim_best: Option<(Vec<I>, I)> = None;
        let rng_r: Vec<I> = (-8..=8).collect();
        let mut stack: Vec<Vec<I>> = vec![vec![]];
        while let Some(pre) = stack.pop() {
            if pre.len() == n {
                if pre.iter().all(|&x| x == 0) {
                    continue;
                }
                let dot: I = pre.iter().zip(v.iter()).map(|(a, b)| a * b).sum();
                if dot == 0 {
                    let l1: I = pre.iter().map(|x| x.abs()).sum();
                    let g = pre.iter().fold(0, |a, &b| gcd(a, b));
                    if best.map_or(true, |b| l1 < b) {
                        best = Some(l1);
                    }
                    if g == 1 && prim_best.as_ref().map_or(true, |(_, b)| l1 < *b) {
                        prim_best = Some((pre.clone(), l1));
                    }
                }
                continue;
            }
            for &x in &rng_r {
                let mut q = pre.clone();
                q.push(x);
                stack.push(q);
            }
        }
        let l1 = match best {
            Some(b) => b,
            None => continue,
        };
        let bound = fsub(fr(1, 2), fr(1, 2 * l1));
        let (ub, tr) = forall_core(&v, lmax, 400000, false);
        if tr {
            trunc += 1;
            continue;
        }
        tot += 1;
        // ML_forall >= ub - tol (certified) and ML_forall <= bound  => need ub - tol <= bound
        if fcmp(fsub(ub, tol), bound) == Ordering::Greater {
            viol += 1;
            println!("RELBOUND VIOLATION v={:?} l1={} bound={} ub={}", v, l1, fmt(bound), fmt(ub));
        }
        if n == 2 {
            eq_checked += 1;
            // equality: ML_forall = bound; certified bracket [ub-tol, ub] must contain bound
            if !(fcmp(fsub(ub, tol), bound) != Ordering::Greater && fcmp(bound, ub) != Ordering::Greater) {
                eq_bad += 1;
                println!("EQUALITY FAIL v={:?} bound={} ub={}", v, fmt(bound), fmt(ub));
            }
        }
    }
    println!("RELCHECK sets={} relation-bound violations={} | n=2 equality checked={} failures={} | truncated(skipped)={}", tot, viol, eq_checked, eq_bad, trunc);
}

fn cmd_univcheck(args: &[String]) {
    // d=2, n=3: B rows (b1,b2), v_i=|b1+b2*N|; ML2 = 1/2 - 1/(2||r||_1), r primitive spanning ker B^T
    let count = pa(args, 0) as usize;
    let mut rng = Rng(pa(args, 1) as u64 | 1);
    let lmax = 9u32;
    let tol = fr(1, 1 << lmax);
    let (mut tot, mut vlow, mut vhigh, mut trunc) = (0, 0, 0, 0);
    let mut worst_gap = fr(0, 1);
    for _ in 0..count {
        let mut b: Vec<(I, I)> = vec![];
        while b.len() < 3 {
            let x = rng.below(5) as I - 2;
            let y = rng.below(5) as I - 2;
            if x == 0 && y == 0 {
                continue;
            }
            if b.iter().any(|&(u, w)| (u, w) == (x, y) || (u, w) == (-x, -y)) {
                continue;
            }
            b.push((x, y));
        }
        let mx = b.iter().map(|&(x, y)| x.abs().max(y.abs())).max().unwrap();
        let nn = 2 * mx + 1 + rng.below(8) as I;
        let c1 = [b[0].0, b[1].0, b[2].0];
        let c2 = [b[0].1, b[1].1, b[2].1];
        let r = [c1[1] * c2[2] - c1[2] * c2[1], c1[2] * c2[0] - c1[0] * c2[2], c1[0] * c2[1] - c1[1] * c2[0]];
        if r.iter().all(|&x| x == 0) {
            continue;
        }
        let g = r.iter().fold(0, |a, &x| gcd(a, x));
        let l1: I = r.iter().map(|x| x.abs() / g).sum();
        let ml2 = fsub(fr(1, 2), fr(1, 2 * l1));
        let cb = b.iter().map(|&(x, _)| x.abs()).max().unwrap(); // sum_{k<d}|b_ik| = |b_i1|
        let v: Vec<I> = b.iter().map(|&(x, y)| (x + y * nn).abs()).collect();
        let (ub, tr) = forall_core(&v, lmax, 300000, false);
        if tr {
            trunc += 1;
            continue;
        }
        tot += 1;
        let lowbound = fsub(ml2, fr(cb, nn));
        if fcmp(ub, lowbound) == Ordering::Less {
            vlow += 1;
            println!("UNIV LOWER VIOLATION B={:?} N={} v={:?} ub={} ml2={} cB/N={}/{}", b, nn, v, fmt(ub), fmt(ml2), cb, nn);
        }
        if fcmp(fsub(ub, tol), ml2) == Ordering::Greater {
            vhigh += 1;
            println!("UNIV UPPER VIOLATION B={:?} N={} v={:?} ub={} ml2={}", b, nn, v, fmt(ub), fmt(ml2));
        }
        let gap = fsub(ml2, ub);
        worst_gap = fmax(worst_gap, fsub(gap, fr(0, 1)));
    }
    println!("UNIVCHECK sets={} lower-bound violations={} upper-bound violations={} truncated={} max (ML2 - UB) seen = {}", tot, vlow, vhigh, trunc, fmt(worst_gap));
}
fn cmd_selftest(args: &[String]) {
    let count = pa(args, 0) as usize;
    let mut rng = Rng(pa(args, 1) as u64 | 1);
    let mut bad = 0;
    for _ in 0..count {
        let n = 1 + rng.below(5) as usize;
        let mut v: Vec<I> = vec![];
        while v.len() < n {
            let x = 1 + rng.below(40) as I;
            if !v.contains(&x) {
                v.push(x);
            }
        }
        let ml = ml_exact(&v);
        let ok1 = mlge(&v, ml.n, ml.d);
        // slightly above must fail
        let eps = fr(1, 1_000_000);
        let up = fadd(ml, eps);
        let ok2 = !mlge(&v, up.n, up.d);
        if !(ok1 && ok2) {
            bad += 1;
            println!("SELFTEST MISMATCH v={:?} ml={}", v, fmt(ml));
        }
    }
    println!("SELFTEST ml_exact vs mlge: {} sets, mismatches {}", count, bad);
    // f_eval at s=0 equals ML
    let mut bad2 = 0;
    for _ in 0..count {
        let n = 2 + rng.below(4) as usize;
        let mut v: Vec<I> = vec![];
        while v.len() < n {
            let x = 1 + rng.below(25) as I;
            if !v.contains(&x) {
                v.push(x);
            }
        }
        let f0 = f_eval(&v, &vec![0; n], 1);
        if fcmp(f0, ml_exact(&v)) != Ordering::Equal {
            bad2 += 1;
        }
    }
    println!("SELFTEST f_eval(s=0) vs ml_exact: mismatches {}", bad2);
    // P2 two methods agree on random P
    let mut bad3 = 0;
    let pr = primes_upto(300);
    for _ in 0..count.min(300) {
        let k = 1 + rng.below(8) as usize;
        let mut p: Vec<I> = vec![];
        while p.len() < k {
            let x = pr[rng.below(pr.len() as u64) as usize];
            if !p.contains(&x) {
                p.push(x);
            }
        }
        let b = 3 + rng.below(8) as I;
        let a = 1 + rng.below((b / 2).max(1) as u64) as I;
        if 2 * a >= b {
            continue;
        }
        let m = [3 as I, 5, 7, 11][rng.below(4) as usize];
        let e1 = p2_breakpoints(a, b, m, &p);
        let (e2, _) = p2_intervals(a, b, m, &p);
        if fcmp(e1, e2) != Ordering::Equal {
            bad3 += 1;
            println!("P2 MISMATCH a/b={}/{} m={} P={:?} {} vs {}", a, b, m, p, fmt(e1), fmt(e2));
        }
    }
    println!("SELFTEST P2 breakpoint vs interval: mismatches {}", bad3);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = args[1].as_str();
    let rest = &args[2..];
    match cmd {
        "cert" => cmd_cert(rest),
        "recon" => cmd_recon(rest),
        "ttest" => cmd_ttest(rest),
        "liftm" => cmd_liftm(rest),
        "forall" => cmd_forall(rest),
        "selftest" => cmd_selftest(rest),
        "relcheck" => cmd_relcheck(rest),
        "univcheck" => cmd_univcheck(rest),
        "sumfree" => {
            let p = parse_list(&rest[0]);
            let mut viol = vec![];
            for i in 0..p.len() {
                for j in i..p.len() {
                    if p.contains(&(p[i] + p[j])) {
                        viol.push((p[i], p[j], p[i] + p[j]));
                    }
                }
            }
            println!("SUMFREE(P alone) violations x+y=z in P: {:?}", viol);
        }
        _ => println!("unknown"),
    }
}
