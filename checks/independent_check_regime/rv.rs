// independent regime check own exact decider + generators.  i128 with checked arithmetic everywhere, no floats.
// ML(V) = max_t min_v ||t v||.  decide(V, p/q): is ML(V) >= p/q ?   (closed condition)
use std::cmp::Ordering;
use std::env;
use std::time::Instant;

type I = i128;
fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn mul(a: I, b: I) -> I { a.checked_mul(b).expect("overflow mul") }
fn add(a: I, b: I) -> I { a.checked_add(b).expect("overflow add") }
fn sub(a: I, b: I) -> I { a.checked_sub(b).expect("overflow sub") }

#[derive(Clone, Copy, Debug)]
struct Fr { n: I, d: I }
fn fr(n: I, d: I) -> Fr {
    assert!(d != 0);
    let (mut n, mut d) = (n, d);
    if d < 0 { n = -n; d = -d; }
    let g = gcd(n, d);
    if g > 1 { n /= g; d /= g; }
    Fr { n, d }
}
fn cmpf(a: Fr, b: Fr) -> Ordering { mul(a.n, b.d).cmp(&mul(b.n, a.d)) }
fn maxf(a: Fr, b: Fr) -> Fr { if cmpf(a, b) == Ordering::Less { b } else { a } }
fn minf(a: Fr, b: Fr) -> Fr { if cmpf(a, b) == Ordering::Greater { b } else { a } }
fn floor_div(n: I, d: I) -> I { n.div_euclid(d) } // d>0
fn ceil_div(n: I, d: I) -> I { -((-n).div_euclid(d)) }

struct Dec { p: I, q: I, speeds: Vec<I>, nodes: u64, limit: u64, aborted: bool, stat: bool }

impl Dec {
    // returns (m_min, m_max, full)
    fn info(&self, lo: Fr, hi: Fr, v: I) -> (I, I, bool) {
        let a = fr(mul(lo.n, v), lo.d);
        let b = fr(mul(hi.n, v), hi.d);
        // m <= b - delta ; m >= a - 1 + delta
        let mmax = floor_div(sub(mul(b.n, self.q), mul(self.p, b.d)), mul(b.d, self.q));
        let mmin = ceil_div(add(sub(mul(a.n, self.q), mul(a.d, self.q)), mul(self.p, a.d)), mul(a.d, self.q));
        let mut full = false;
        if mmin == mmax {
            let m = mmin;
            let s = fr(add(mul(m, self.q), self.p), self.q);
            let e = fr(sub(mul(add(m, 1), self.q), self.p), self.q);
            full = cmpf(s, a) != Ordering::Greater && cmpf(b, e) != Ordering::Greater;
        }
        (mmin, mmax, full)
    }
    fn dfs(&mut self, lo: Fr, hi: Fr, rem: Vec<usize>) -> bool {
        self.nodes += 1;
        if self.nodes > self.limit { self.aborted = true; return false; }
        let mut keep: Vec<usize> = Vec::with_capacity(rem.len());
        let mut best: Option<(I, usize, I, I)> = None; // count, idx, mmin, mmax
        for &i in &rem {
            let v = self.speeds[i];
            let (mmin, mmax, full) = self.info(lo, hi, v);
            let cnt = mmax - mmin + 1;
            if cnt <= 0 { return false; }
            if full { continue; }
            keep.push(i);
            if self.stat { best = Some((cnt, i, mmin, mmax)); // first non-full speed in the fixed order
                for &j in rem.iter().skip_while(|&&j| j != i).skip(1) { keep.push(j); }
                break; }
            match best { Some((c, _, _, _)) if c <= cnt => {}, _ => best = Some((cnt, i, mmin, mmax)) }
        }
        let (_, i, mmin, mmax) = match best { None => return true, Some(x) => x };
        let v = self.speeds[i];
        let rest: Vec<usize> = keep.into_iter().filter(|&j| j != i).collect();
        let mut m = mmin;
        while m <= mmax {
            let s = fr(add(mul(m, self.q), self.p), mul(self.q, v));
            let e = fr(sub(mul(add(m, 1), self.q), self.p), mul(self.q, v));
            let nlo = maxf(lo, s);
            let nhi = minf(hi, e);
            if cmpf(nlo, nhi) != Ordering::Greater {
                if self.dfs(nlo, nhi, rest.clone()) { return true; }
                if self.aborted { return false; }
            }
            m += 1;
        }
        false
    }
}

// returns Some(bool) or None if node limit hit
fn decide(speeds: &[I], p: I, q: I, limit: u64) -> (Option<bool>, u64) {
    let mut v: Vec<I> = speeds.to_vec(); v.sort(); v.dedup(); if std::env::var("ORDER").map(|x| x == "desc").unwrap_or(false) { v.reverse(); }
    assert!(2 * p <= q && p > 0);
    let n = v.len();
    let mut d = Dec { p, q, speeds: v, nodes: 0, limit, aborted: false, stat: std::env::var("ORDER").map(|x| x == "desc").unwrap_or(false) };
    let r = d.dfs(fr(0, 1), fr(1, 2), (0..n).collect());
    if d.aborted { (None, d.nodes) } else { (Some(r), d.nodes) }
}

// brute force: candidates (m+delta)/v
fn brute(speeds: &[I], p: I, q: I) -> bool {
    let mut cands: Vec<Fr> = vec![];
    for &v in speeds { for m in 0..v { cands.push(fr(add(mul(m, q), p), mul(q, v))); } }
    'c: for t in cands {
        for &v in speeds {
            let x = fr(mul(t.n, v), t.d);
            let fl = floor_div(x.n, x.d);
            let f = fr(sub(x.n, mul(fl, x.d)), x.d);
            if cmpf(f, fr(p, q)) == Ordering::Less || cmpf(f, fr(sub(q, p), q)) == Ordering::Greater { continue 'c; }
        }
        return true;
    }
    false
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}
fn modinv(a: I, m: I) -> I { // a coprime m
    let (mut r0, mut r1, mut s0, mut s1) = (m, a.rem_euclid(m), 0 as I, 1 as I);
    while r1 != 0 { let qq = r0 / r1; let t = r0 - qq * r1; r0 = r1; r1 = t; let t = s0 - qq * s1; s0 = s1; s1 = t; }
    assert!(r0 == 1, "modinv not coprime");
    s0.rem_euclid(m)
}
fn is_prime(n: I) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }
fn prime_factors(n: I) -> Vec<I> { let mut r = vec![]; let mut m = n; let mut d = 2; while d * d <= m { if m % d == 0 { r.push(d); while m % d == 0 { m /= d; } } d += 1; } if m > 1 { r.push(m); } r }

#[derive(Clone)]
struct Sys { h: I, primes: Vec<I>, z: Vec<I>, x: Vec<(I, I)> } // x: (r,q)

#[derive(Clone, Copy, Default)]
struct Opt { no_ref: bool, no_clock: bool, wrong: u8 } // wrong: 0 none, 1 all, 2 every second

fn build(s: &Sys, o: Opt) -> Vec<I> {
    let h = s.h; let m = h - 1; let k = h - 2;
    let pp: I = s.primes.iter().product();
    let l = h * pp;
    let ml = mul(m, l);
    let mut v: Vec<I> = vec![];
    if !o.no_clock { for j in 1..=k { v.push(mul(j, l)); } }
    if !o.no_ref {
        for b in 2..h { if 2 * b < h && gcd(b, h) == 1 { v.push(ml / h * b); } }
        for &ell in &prime_factors(h) { if ell < h { v.push(ml / ell); } }
    }
    for &p in &s.z { v.push(ml / p); }
    for (idx, &(r, q)) in s.x.iter().enumerate() {
        let wrong = o.wrong == 1 || (o.wrong == 2 && idx % 2 == 1);
        let target = if wrong { r.rem_euclid(q) } else { modinv(r, q) }; // c = target mod q, c = 1 mod h
        // c = 1 + h*kk, kk = (target-1)*h^{-1} mod q
        let kk = ((target - 1).rem_euclid(q) * modinv(h, q)).rem_euclid(q);
        let c = 1 + h * kk;
        assert!(c >= 1 && c < h * q);
        assert!(ml % (h * q) == 0);
        v.push(mul(c, ml / (h * q)));
    }
    v.sort(); v.dedup(); v
}
fn solvable(s: &Sys) -> bool {
    let pp: I = s.primes.iter().product();
    for x in 0..pp {
        if s.z.iter().any(|&p| x % p == 0) { continue; }
        if s.x.iter().any(|&(r, q)| (x - r).rem_euclid(q) == 0) { continue; }
        return true;
    }
    false
}
fn pad(v: &mut Vec<I>, l: I, m: I, target: usize) -> bool {
    // add jL, j>M, M does not divide j, until |V| = target
    if v.len() > target { return false; }
    let mut j = m + 1;
    while v.len() < target { if j % m != 0 { v.push(mul(j, l)); } j += 1; }
    v.sort(); v.dedup();
    v.len() == target
}

fn dl(m: I) -> (I, I) { (m * m - 1, m * m * m) } // 1/M - 1/M^3
fn gauss_msg(r: (Option<bool>, u64)) -> String { match r.0 { Some(b) => format!("{}({}n)", if b { "Y" } else { "N" }, r.1), None => format!("?({}n)", r.1) } }

fn main() {
    let a: Vec<String> = env::args().collect();
    let mode = a[1].as_str();
    match mode {
        "selftest" => {
            let mut rng = Rng(88172645463325252);
            let cnt: usize = a[2].parse().unwrap();
            let (mut yes, mut bad, mut ctrl) = (0, 0, 0);
            for _ in 0..cnt {
                let n = 1 + rng.below(5) as usize;
                let sp: Vec<I> = (0..n).map(|_| 1 + rng.below(40) as I).collect();
                let q = 3 + rng.below(40) as I; let p = 1 + rng.below((q as u64 - 1) / 2).max(0) as I;
                if 2 * p > q { continue; }
                let b = brute(&sp, p, q);
                let (d, _) = decide(&sp, p, q, 100_000_000);
                if Some(b) != d { bad += 1; println!("MISMATCH {:?} {}/{}", sp, p, q); }
                if b { yes += 1; }
                if 2 * (p + 1) <= q { let d2 = decide(&sp, p + 1, q, 100_000_000).0; if d2 != Some(b) { ctrl += 1; } }
            }
            println!("selftest {} instances, yes {}, mismatches {}, control(threshold+1 disagrees) {}", cnt, yes, bad, ctrl);
            // tight sets {1..n}: yes at 1/(n+1), no just above
            for n in 1..=9i128 {
                let sp: Vec<I> = (1..=n).collect();
                let y = decide(&sp, 1, n + 1, 1 << 40).0; let nn = decide(&sp, n + 2, (n + 1) * (n + 2) * 0 + (n + 1) * (n + 2) + 0 + 0, 1 << 40).0;
                // threshold 1/(n+1) + something: p/q = (n+2)/((n+1)(n+2)+... ) use 1/(n+1)+1/((n+1)^3)
                let _ = nn;
                let (pp, qq) = ((n + 1) * (n + 1) + 1, (n + 1) * (n + 1) * (n + 1));
                let nn = if 2 * pp <= qq { decide(&sp, pp, qq, 1 << 40).0 } else { Some(false) };
                println!("[1..{}]: at 1/(n+1) {:?}, at 1/(n+1)+1/(n+1)^3 {:?}", n, y, nn);
            }
        }
        "si" => {
            // si seed count maxprod maxx h1 h2 ...
            let seed: u64 = a[2].parse().unwrap(); let cnt: usize = a[3].parse().unwrap();
            let maxprod: I = a[4].parse().unwrap(); let maxx: usize = a[5].parse().unwrap();
            let limit: u64 = a[6].parse().unwrap();
            let hs: Vec<I> = a[7..].iter().map(|x| x.parse().unwrap()).collect();
            let mut rng = Rng(seed * 2654435761 + 12345);
            for _ in 0..20 { rng.next(); }
            let (mut tot, mut agree, mut dis, mut unres, mut sol, mut unsol) = (0, 0, 0, 0, 0, 0);
            let (mut c_ref, mut c_clk, mut c_low, mut c_wr, mut cn_unsol) = (0, 0, 0, 0, 0);
            let mut done = 0usize;
            while done < cnt {
                let h = hs[rng.below(hs.len() as u64) as usize]; let m = h - 1;
                let cand: Vec<I> = (2..=31).filter(|&p| is_prime(p) && h % p != 0 && p < m).collect();
                let np = 1 + rng.below(3) as usize;
                let mut pr: Vec<I> = vec![];
                for _ in 0..np { let p = cand[rng.below(cand.len() as u64) as usize]; if !pr.contains(&p) { pr.push(p); } }
                pr.sort();
                let pp: I = pr.iter().product();
                if pp > maxprod { continue; }
                // Z: forced primes dividing M, others at random
                let mut z: Vec<I> = pr.iter().cloned().filter(|&p| m % p == 0 || rng.below(2) == 0).collect();
                z.sort();
                // divisors q of pp with 2<=q<=M-1
                let mut divs: Vec<I> = vec![];
                for mask in 1..(1u32 << pr.len()) { let mut q = 1; for (i, &p) in pr.iter().enumerate() { if mask >> i & 1 == 1 { q *= p; } } if q >= 2 && q <= m - 1 { divs.push(q); } }
                if divs.is_empty() { continue; }
                // sequential exclusions until unsolvable
                let mut s = Sys { h, primes: pr.clone(), z: z.clone(), x: vec![] };
                let mut states: Vec<Sys> = vec![];
                let mut guard = 0;
                loop {
                    if !solvable(&s) { states.push(s.clone()); break; }
                    if rng.below(5) == 0 || s.x.is_empty() { states.push(s.clone()); }
                    if s.x.len() >= maxx { break; }
                    let q = divs[rng.below(divs.len() as u64) as usize];
                    let r = loop { let r = 1 + rng.below(q as u64 - 1) as I; if gcd(r, q) == 1 { break r; } };
                    // exclude zero class sometimes handled by Z; r coprime to q
                    s.x.push((r, q));
                    guard += 1; if guard > 200 { break; }
                }
                // keep the last solvable state and the first unsolvable if any
                let last = states.len();
                for (si, st) in states.iter().enumerate() {
                    if si + 3 < last { continue; } // only last 3 states (near critical)
                    let truth = solvable(st);
                    let v = build(st, Opt::default());
                    let (ds, d1) = { let (p, q) = dl(m); decide(&v, p, q, limit) };
                    let (d2, d2n) = decide(&v, 1, m, limit);
                    let (p3, q3) = (m * m + 1, m * m * m); // 1/M + 1/M^3
                    let d3 = decide(&v, p3, q3, limit);
                    tot += 1; if truth { sol += 1 } else { unsol += 1 }
                    let ok = ds == Some(truth) && d2 == Some(truth) && d3.0 == Some(false);
                    if ds.is_none() || d2.is_none() || d3.0.is_none() { unres += 1; } else if ok { agree += 1; } else { dis += 1; println!("DISAGREE h={} primes={:?} z={:?} x={:?} truth={} d*={:?} d1/M={:?} dabove={:?}", h, st.primes, st.z, st.x, truth, ds, d2, d3.0); }
                    // controls (only on unsolvable states to get strong signal)
                    if !truth {
                        cn_unsol += 1;
                        let vr = build(st, Opt { no_ref: true, ..Opt::default() });
                        let vc = build(st, Opt { no_clock: true, ..Opt::default() });
                        let (p, q) = dl(m);
                        if decide(&vr, p, q, limit).0 == Some(true) { c_ref += 1; }
                        if decide(&vc, p, q, limit).0 == Some(true) { c_clk += 1; }
                        // threshold below 1/h: delta = 1/h - 1/h^3
                        if decide(&v, h * h - 1, h * h * h, limit).0 == Some(true) { c_low += 1; }
                    }
                    // wrong multiplier on every second incongruence: compare with truth of TRUE system
                    if st.x.len() >= 2 {
                        let vw = build(st, Opt { wrong: 2, ..Opt::default() });
                        let (p, q) = dl(m);
                        let dw = decide(&vw, p, q, limit).0;
                        if dw.is_some() && dw != Some(truth) { c_wr += 1; }
                    }
                    println!("h={} P={:?} Z={:?} |X|={} nspeeds={} truth={} d*={} d1/M={} d>{} ", h, st.primes, st.z, st.x.len(), v.len(), truth, gauss_msg((ds, d1)), gauss_msg((d2, d2n)), gauss_msg(d3));
                }
                done += 1;
            }
            println!("SI SUMMARY instances {} agree {} disagree {} unresolved {} (solvable {}, unsolvable {}); controls on {} unsolvable: ref-omitted->yes {}, clock-omitted->yes {}, thr<1/h->yes {}; wrong-mult-every-second disagreements with true answer {}", tot, agree, dis, unres, sol, unsol, cn_unsol, c_ref, c_clk, c_low, c_wr);
        }
        "cnf" => {
            // cnf seed count h cnum cden nv nclauses force_unsat(0/1) limit
            let seed: u64 = a[2].parse().unwrap(); let cnt: usize = a[3].parse().unwrap();
            let h: I = a[4].parse().unwrap(); let cn: I = a[5].parse().unwrap(); let cd: I = a[6].parse().unwrap();
            let nv: usize = a[7].parse().unwrap(); let ncl: usize = a[8].parse().unwrap(); let fu: u8 = a[9].parse().unwrap();
            let limit: u64 = a[10].parse().unwrap();
            let m = h - 1;
            let mut rng = Rng(seed * 2654435761 + 99991);
            for _ in 0..20 { rng.next(); }
            // variable primes: first nv odd primes not dividing h
            let mut vp: Vec<I> = vec![]; let mut c = 3; while vp.len() < nv { if is_prime(c) && h % c != 0 { vp.push(c); } c += 2; }
            let mut tally = (0, 0, 0, 0usize, 0usize); // instances, correct, wrong, unresolved, sat
            let mut ctrl = (0, 0);
            for _ in 0..cnt {
                // clauses: width 3 on distinct variables (width min(3,nv)); literals (var, positive)
                let w = if fu == 2 { 1 } else { nv.min(3) };
                let mut cls: Vec<Vec<(usize, bool)>> = vec![];
                if fu == 2 { cls.push(vec![(0, true)]); cls.push(vec![(0, false)]); }
                if fu == 1 && w == nv { for mask in 0..(1u32 << w) { cls.push((0..w).map(|i| (i, mask >> i & 1 == 1)).collect()); } }
                while cls.len() < ncl.max(if fu == 1 { 1usize << w } else { 0 }) {
                    let mut vs: Vec<usize> = vec![];
                    while vs.len() < w { let x = rng.below(nv as u64) as usize; if !vs.contains(&x) { vs.push(x); } }
                    vs.sort();
                    cls.push(vs.iter().map(|&x| (x, rng.below(2) == 0)).collect());
                }
                // brute-force satisfiability
                let mut sat = false;
                for asg in 0..(1u32 << nv) { if cls.iter().all(|c| c.iter().any(|&(x, pos)| ((asg >> x) & 1 == 1) == pos)) { sat = true; break; } }
                // system
                let mut x: Vec<(I, I)> = vec![];
                for &p in &vp { for r in 3..p { x.push((r, p)); } }
                for c in &cls {
                    let q: I = c.iter().map(|&(i, _)| vp[i]).product();
                    assert!(q <= m - 1, "clause modulus too large");
                    // r = 1 mod prime of positive literal, 2 mod prime of negative literal (CRT)
                    let mut r = 0;
                    for rr in 0..q { if c.iter().all(|&(i, pos)| rr % vp[i] == if pos { 1 } else { 2 }) { r = rr; break; } }
                    x.push((r, q));
                }
                let s = Sys { h, primes: vp.clone(), z: vp.clone(), x };
                let pp: I = vp.iter().product(); let l = h * pp;
                let mut v = build(&s, Opt::default());
                let nv0 = v.len();
                let target = (cn * m / cd - 1) as usize; assert!((cn * m) % cd == 0, "cM not integer");
                if !pad(&mut v, l, m, target) { println!("INFEASIBLE padding: |V0|={} > cM-1={}", nv0, target); return; }
                assert!(v.len() as I + 1 == cn * m / cd);
                let t0 = Instant::now();
                let (ds, d1) = { let (p, q) = dl(m); decide(&v, p, q, limit) };
                let (d2, d2n) = decide(&v, 1, m, limit);
                let (p3, q3) = (m * m + 1, m * m * m);
                let d3 = if std::env::var("SKIPABOVE").is_ok() { (Some(false), 0) } else { decide(&v, p3, q3, limit) };
                tally.0 += 1; if sat { tally.4 += 1; }
                let okk = ds == Some(sat) && d2 == Some(sat) && d3.0 == Some(false);
                if ds.is_none() || d2.is_none() || d3.0.is_none() { tally.3 += 1; } else if okk { tally.1 += 1; } else { tally.2 += 1; }
                println!("CNF h={} M={} c={}/{} nv={} ncl={} sat={} |V|={} (|V0|={}) |V|+1=cM={}  d*={} d1/M={} d>1/M={}  {:.1}s", h, m, cn, cd, nv, cls.len(), sat, v.len(), nv0, (v.len() as I + 1) == cn * m / cd, gauss_msg((ds, d1)), gauss_msg((d2, d2n)), gauss_msg(d3), t0.elapsed().as_secs_f64());
                // controls on unsat instances: reference omitted
                if !sat {
                    ctrl.0 += 1;
                    let mut vr = build(&s, Opt { no_ref: true, ..Opt::default() });
                    pad(&mut vr, l, m, target);
                    let (p, q) = dl(m);
                    let r = decide(&vr, p, q, limit);
                    if r.0 == Some(true) { ctrl.1 += 1; }
                    println!("  control no-ref (unsat instance): {}", gauss_msg(r));
                }
            }
            println!("CNF SUMMARY instances {} correct {} wrong {} unresolved {} (satisfiable {}); no-ref controls on unsat: {} of which become yes {}", tally.0, tally.1, tally.2, tally.3, tally.4, ctrl.0, ctrl.1);
        }
        _ => panic!("mode"),
    }
}
