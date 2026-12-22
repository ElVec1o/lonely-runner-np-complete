// D052_regime_fable: exact checks for the "clock + reference + single speeds" reduction.
// All arithmetic i128, every product checked (overflow aborts). Build: rustc -O -C overflow-checks=on reg.rs
use std::env;
type I = i128;
fn mul(a: I, b: I) -> I { a.checked_mul(b).expect("OVERFLOW") }
fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
#[derive(Clone, Copy)]
struct Fr { n: I, d: I }
fn le(a: Fr, b: Fr) -> bool { mul(a.n, b.d) <= mul(b.n, a.d) }
// speed = top * num / den ; constraint || tau * num / den || >= dp/dq for tau = t * top
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Sp { num: I, den: I }
struct Ctx { sp: Vec<Sp>, dp: I, dq: I, nodes: u64 }
fn dfs(c: &mut Ctx, idx: usize, lo: Fr, hi: Fr) -> bool {
    if idx == c.sp.len() { return true; }
    c.nodes += 1;
    let (num, den) = (c.sp[idx].num, c.sp[idx].den);
    let kmin = mul(lo.n, num).div_euclid(mul(lo.d, den)) - 1;
    let kmax = mul(hi.n, num).div_euclid(mul(hi.d, den)) + 1;
    let dd = mul(num, c.dq);
    let mut k = if kmin < 0 { 0 } else { kmin };
    while k <= kmax {
        let a = Fr { n: mul(den, mul(k, c.dq) + c.dp), d: dd };
        let b = Fr { n: mul(den, mul(k + 1, c.dq) - c.dp), d: dd };
        let l = if le(a, lo) { lo } else { a };
        let h = if le(hi, b) { hi } else { b };
        if le(l, h) && dfs(c, idx + 1, l, h) { return true; }
        k += 1;
    }
    false
}
// decide: exists tau in [0, top*frac] with all constraints; half = use [0, top/2]
fn decide(sp: &[Sp], top: I, dp: I, dq: I, half: bool) -> (bool, u64) {
    let mut c = Ctx { sp: sp.to_vec(), dp, dq, nodes: 0 };
    let hi = if half { Fr { n: top, d: 2 } } else { Fr { n: top, d: 1 } };
    let r = dfs(&mut c, 0, Fr { n: 0, d: 1 }, hi);
    (r, c.nodes)
}
// independent brute force for integer speeds: witness t = (m + delta)/v, every v, every m
fn brute(vs: &[I], dp: I, dq: I) -> bool {
    for &v in vs {
        let dd = mul(v, dq);
        for m in 0..v {
            let tn = mul(m, dq) + dp; // t = tn/dd
            let mut ok = true;
            for &w in vs {
                let r = mul(w, tn).rem_euclid(dd);
                let mn = if r < dd - r { r } else { dd - r };
                if mul(mn, dq) < mul(dp, dd) { ok = false; break; }
            }
            if ok { return true; }
        }
    }
    false
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n } }
fn inv_mod(a: I, m: I) -> I { // brute inverse, m small
    let a = a.rem_euclid(m); for x in 1..m { if (a * x) % m == 1 { return x; } } panic!("no inverse {} mod {}", a, m) }
fn prime_factors(mut x: I) -> Vec<I> { let mut v = vec![]; let mut p = 2; while p * p <= x { if x % p == 0 { v.push(p); while x % p == 0 { x /= p; } } p += 1; } if x > 1 { v.push(x); } v }

// SI instance: h, primes ps (pairwise distinct, coprime to h), zero[i] = exclude 0 mod ps[i],
// excl = list of (r, q): exclude N = r mod q, q a product of some ps, q <= M-1, r unit mod q.
struct Inst { h: I, ps: Vec<I>, zero: Vec<bool>, excl: Vec<(I, I)> }
// mode bits: 1 = omit reference speeds, 2 = wrong multiplier (c = r mod q instead of r^{-1}), 4 = omit clock
fn build(ins: &Inst, mode: u32) -> (Vec<Sp>, I, usize) {
    let h = ins.h; let m = h - 1; let k = h - 2;
    let mut l: I = h; for &p in &ins.ps { assert!(gcd(p, h) == 1); l = mul(l, p); }
    let top = mul(m, l);
    let mut sp: Vec<Sp> = vec![];
    let push = |sp: &mut Vec<Sp>, num: I, den: I| { let g = gcd(num, den); let s = Sp { num: num / g, den: den / g };
        assert!(top % s.den == 0, "speed not an integer"); if !sp.contains(&s) { sp.push(s); } };
    // clock; order only affects the search time (env CLOCK_DESC=1: largest multiple first)
    if mode & 4 == 0 { if std::env::var("CLOCK_DESC").is_ok() { for j in (1..=k).rev() { push(&mut sp, j, m); } } else { for j in 1..=k { push(&mut sp, j, m); } } }
    for p in prime_factors(h) { if p < h { push(&mut sp, 1, p); } }
    if mode & 1 == 0 { let mut b = 2; while 2 * b < h { if gcd(b, h) == 1 { push(&mut sp, b, h); } b += 1; } }
    for (i, &p) in ins.ps.iter().enumerate() { if ins.zero[i] { assert!(p <= m); push(&mut sp, 1, p); } }
    for (ei, &(r, q)) in ins.excl.iter().enumerate() {
        assert!(q >= 2 && q <= m - 1 && gcd(q, h) == 1 && gcd(r, q) == 1);
        // control mode 2: every second exclusion gets the wrong multiplier (a uniform change would be a bijection x -> 1/x)
        let target = if mode & 2 == 0 || ei % 2 == 0 { inv_mod(r, q) } else { r.rem_euclid(q) };
        // c = 1 mod h, c = target mod q, 0 < c < hq
        let mut c = 1; while c % q != target { c += h; }
        assert!(c < h * q);
        push(&mut sp, c, mul(h, q));
    }
    let n = sp.len();
    (sp, top, n)
}
fn si_brute(ins: &Inst) -> bool {
    let mut pp: I = 1; for &p in &ins.ps { pp *= p; }
    'x: for x in 0..pp {
        for (i, &p) in ins.ps.iter().enumerate() { if ins.zero[i] && x % p == 0 { continue 'x; } }
        for &(r, q) in &ins.excl { if (x - r).rem_euclid(q) == 0 { continue 'x; } }
        return true;
    }
    false
}
fn main() {
    let a: Vec<String> = env::args().collect();
    match a[1].as_str() {
        "selftest" => {
            let mut rng = Rng(0x9E3779B97F4A7C15);
            let (mut tot, mut yes, mut mism, mut ctrl) = (0, 0, 0, 0);
            for _ in 0..4000 {
                let n = 1 + rng.below(5) as usize; let mut vs: Vec<I> = vec![];
                while vs.len() < n { let v = 1 + rng.below(40) as I; if !vs.contains(&v) { vs.push(v); } }
                let dq = 2 + rng.below(40) as I; let dp = 1 + rng.below((dq / 2) as u64) as I;
                let sp: Vec<Sp> = vs.iter().map(|&v| Sp { num: v, den: 1 }).collect();
                let (d1, _) = decide(&sp, 1, dp, dq, false); let (d2, _) = decide(&sp, 1, dp, dq, true);
                let b = brute(&vs, dp, dq);
                tot += 1; if b { yes += 1; } if d1 != b || d2 != b { mism += 1; println!("MISMATCH {:?} {}/{} dfs={} half={} brute={}", vs, dp, dq, d1, d2, b); }
                // control: decider at a higher threshold must disagree sometimes
                if dp + 1 <= dq / 2 { let (d3, _) = decide(&sp, 1, dp + 1, dq, false); if d3 != b { ctrl += 1; } }
            }
            // tight sets
            for n in 1..=9 { let sp: Vec<Sp> = (1..=n).map(|v| Sp { num: v, den: 1 }).collect();
                let (y, _) = decide(&sp, 1, 1, n + 1, false); let (z, _) = decide(&sp, 1, 1000 + 1, 1000 * (n + 1), false);
                println!("tight n={} at 1/(n+1): {} ; just above: {}", n, y, z); }
            println!("SELFTEST total={} yes={} mismatches={} control_disagreements={}", tot, yes, mism, ctrl);
        }
        "si" => {
            // args: seed count h1,h2,... maxprod
            let seed: u64 = a[2].parse().unwrap(); let count: usize = a[3].parse().unwrap();
            let hs: Vec<I> = a[4].split(',').map(|s| s.parse().unwrap()).collect();
            let maxprod: I = a[5].parse().unwrap();
            let mut rng = Rng(seed);
            let small = [3, 5, 7, 11, 13, 17, 19, 23];
            let (mut tot, mut sat, mut agree, mut dis) = (0, 0, 0, 0);
            let (mut top_ok, mut top_bad) = (0, 0);
            let (mut c1n, mut c1flip, mut c2n, mut c2flip, mut c3n, mut c3flip, mut c4n, mut c4flip) = (0, 0, 0, 0, 0, 0, 0, 0);
            let mut maxn = 0; let mut maxnodes = 0u64; let mut worst_ratio: f64 = 0.0;
            for it in 0..count {
                let h = hs[rng.below(hs.len() as u64) as usize]; let m = h - 1;
                // primes
                let cand: Vec<I> = small.iter().cloned().filter(|&p| gcd(p, h) == 1 && p <= m).collect();
                let np = 1 + rng.below(3) as usize; let mut ps: Vec<I> = vec![]; let mut prod: I = 1; let mut guard = 0;
                while ps.len() < np && guard < 50 { guard += 1; let p = cand[rng.below(cand.len() as u64) as usize];
                    if !ps.contains(&p) && prod * p <= maxprod { ps.push(p); prod *= p; } }
                if ps.is_empty() { continue; }
                let zero: Vec<bool> = ps.iter().map(|&p| m % p == 0 || rng.below(4) != 0).collect();
                // moduli: all products of non-empty subsets with q <= m-1
                let mut qs: Vec<I> = vec![];
                for mask in 1..(1u32 << ps.len()) { let mut q: I = 1; for i in 0..ps.len() { if mask >> i & 1 == 1 { q *= ps[i]; } } if q <= m - 1 { qs.push(q); } }
                let dens = [25u64, 45, 65, 80, 92][rng.below(5) as usize];
                let mut excl: Vec<(I, I)> = vec![];
                for &q in &qs { let pr = if prime_factors(q).len() == 1 { dens } else { dens / 3 + 5 };
                    for r in 1..q { if gcd(r, q) == 1 && rng.below(100) < pr { excl.push((r, q)); } } }
                let ins = Inst { h, ps: ps.clone(), zero, excl };
                let truth = si_brute(&ins);
                let (sp, top, n) = build(&ins, 0);
                let (dp, dq) = (m * m - 1, m * m * m); // delta = 1/M - 1/M^3
                let (d, nodes) = decide(&sp, top, dp, dq, true);
                tot += 1; if truth { sat += 1; } if d == truth { agree += 1; } else { dis += 1; println!("DISAGREE it={} h={} ps={:?} excl={:?} truth={} lonely={}", it, h, ps, ins.excl, truth, d); }
                if n > maxn { maxn = n; } if nodes > maxnodes { maxnodes = nodes; }
                let ratio = n as f64 / m as f64; if ratio > worst_ratio { worst_ratio = ratio; }
                // yes instances must be yes at 1/M exactly; no instances are then no there too
                let (dt, _) = decide(&sp, top, 1, m, true);
                if dt == truth { top_ok += 1; } else { top_bad += 1; println!("TOP-MISMATCH it={} h={} truth={} at1/M={}", it, h, truth, dt); }
                if !truth {
                    // control 1: reference omitted -> should become yes (for at least some)
                    let (s1, t1, _) = build(&ins, 1); let (d1, _) = decide(&s1, t1, dp, dq, true); c1n += 1; if d1 { c1flip += 1; }
                    // control 3: threshold below 1/h
                    let (d3, _) = decide(&sp, top, h * h - 1, h * h * h, true); c3n += 1; if d3 { c3flip += 1; }
                    // control 4: clock omitted
                    let (s4, t4, _) = build(&ins, 4); let (d4, _) = decide(&s4, t4, dp, dq, true); c4n += 1; if d4 { c4flip += 1; }
                }
                // control 2: wrong multiplier, compare with the true SI answer
                let (s2, t2, _) = build(&ins, 2); let (d2, _) = decide(&s2, t2, dp, dq, true); c2n += 1; if d2 != truth { c2flip += 1; }
            }
            println!("SI total={} sat={} unsat={} agree={} DISAGREE={} | at 1/M: ok={} bad={} | max n={} max nodes={} max n/M={:.3}", tot, sat, tot - sat, agree, dis, top_ok, top_bad, maxn, maxnodes, worst_ratio);
            println!("CONTROLS noref: {}/{} unsat became yes | wrongmult: {}/{} disagree with SI | below 1/h: {}/{} unsat became yes | noclock: {}/{} unsat became yes", c1flip, c1n, c2flip, c2n, c3flip, c3n, c4flip, c4n);
        }
        "sat3" => {
            // 3 variables on primes p1,p2,p3; residue 1 = false, 2 = true; h given; clause set = mask over the 8 falsifying patterns
            let h: I = a[2].parse().unwrap(); let ps: Vec<I> = a[3].split(',').map(|s| s.parse().unwrap()).collect();
            let masks: Vec<u32> = a[4].split(',').map(|s| s.parse().unwrap()).collect();
            let m = h - 1; let q = ps[0] * ps[1] * ps[2];
            for &mask in &masks {
                let mut excl: Vec<(I, I)> = vec![];
                for &p in &ps { for r in 3..p { excl.push((r, p)); } }
                for pat in 0..8u32 { if mask >> pat & 1 == 1 {
                    // falsifying residues: bit i of pat = residue (1 or 2) of variable i that is forbidden jointly
                    let mut r = 0; for x in 0..q { if (0..3).all(|i| x % ps[i] == 1 + ((pat >> i) & 1) as I) { r = x; break; } }
                    excl.push((r, q)); } }
                let ins = Inst { h, ps: ps.clone(), zero: vec![true; 3], excl };
                let truth = si_brute(&ins); let sat_truth = mask != 255;
                let (sp, top, n) = build(&ins, 0);
                let (d, nodes) = decide(&sp, top, m * m - 1, m * m * m, true);
                let (dt, _) = decide(&sp, top, 1, m, true);
                println!("SAT3 h={} mask={} clauses={} sat={} si_brute={} lonely(delta)={} lonely(1/M)={} n={} M={} n/M={:.4} delta*(n+1)={:.4} nodes={} {}", h, mask, mask.count_ones(), sat_truth, truth, d, dt, n, m,
                    n as f64 / m as f64, (n + 1) as f64 * (1.0 / m as f64 - 1.0 / (m as f64).powi(3)), nodes, if d == sat_truth && dt == sat_truth && truth == sat_truth { "OK" } else { "FAIL" });
            }
        }
        "cnf" => {
            // random CNF on 3 variables (primes ps, residue 1 = false, 2 = true), clauses of width 1..3.
            // args: seed count h p1,p2,p3 padc   (padc = 0: no padding; else pad with j*L, j>M, M not | j, to n+1 = padc*M)
            let seed: u64 = a[2].parse().unwrap(); let count: usize = a[3].parse().unwrap();
            let h: I = a[4].parse().unwrap(); let ps: Vec<I> = a[5].split(',').map(|s| s.parse().unwrap()).collect();
            let padc: I = a[6].parse().unwrap();
            let m = h - 1; let mut rng = Rng(seed);
            let (mut tot, mut nsat, mut ok, mut bad, mut c1n, mut c1f) = (0, 0, 0, 0, 0, 0);
            let mut maxn = 0; let mut minratio: f64 = 9.0;
            for it in 0..count {
                let ncl = 2 + rng.below(11) as usize;
                let mut clauses: Vec<Vec<(usize, I)>> = vec![]; // (variable, falsifying residue)
                for _ in 0..ncl { let mut cl: Vec<(usize, I)> = vec![];
                    for i in 0..3 { if rng.below(3) != 0 { cl.push((i, 1 + rng.below(2) as I)); } }
                    if cl.is_empty() { cl.push((rng.below(3) as usize, 1 + rng.below(2) as I)); }
                    clauses.push(cl); }
                // truth by brute force over the 8 assignments (independent of the congruence machinery)
                let mut sat = false;
                for asg in 0..8u32 { let val = |i: usize| 1 + ((asg >> i) & 1) as I;
                    if clauses.iter().all(|cl| cl.iter().any(|&(i, f)| val(i) != f)) { sat = true; } }
                let mut excl: Vec<(I, I)> = vec![];
                for &p in &ps { for r in 3..p { excl.push((r, p)); } }
                for cl in &clauses { let mut q: I = 1; for &(i, _) in cl { q *= ps[i]; }
                    let mut r = 0; for x in 1..q { if cl.iter().all(|&(i, f)| x % ps[i] == f) { r = x; break; } }
                    assert!(r > 0); if !excl.contains(&(r, q)) { excl.push((r, q)); } }
                let ins = Inst { h, ps: ps.clone(), zero: vec![true; 3], excl };
                assert!(si_brute(&ins) == sat, "SI encoding of the formula is wrong");
                let (mut sp, top, mut n) = build(&ins, 0);
                if padc > 0 { let target = (padc * m - 1) as usize; assert!(n <= target, "too many speeds to pad");
                    let mut j = m + 1; while n < target { if j % m != 0 { sp.push(Sp { num: j, den: m }); n += 1; } j += 1; } }
                let (d, _) = decide(&sp, top, m * m - 1, m * m * m, true);
                let (dt, _) = decide(&sp, top, 1, m, true);
                // just above 1/M must always be no (V contains L*[K])
                let (da, _) = decide(&sp, top, m * m + 1, m * m * m, true);
                tot += 1; if sat { nsat += 1; }
                println!("inst {} sat={} delta*={} 1/M={} above={} n={}", it, sat, d, dt, da, n);
                if d == sat && dt == sat && !da { ok += 1; } else { bad += 1; println!("FAIL it={} clauses={:?} sat={} lonely(delta*)={} lonely(1/M)={} above={}", it, clauses, sat, d, dt, da); }
                if n > maxn { maxn = n; } let ratio = (n + 1) as f64 / m as f64; if ratio < minratio { minratio = ratio; }
                if !sat { let (s1, t1, _) = build(&ins, 1); let (d1, _) = decide(&s1, t1, m * m - 1, m * m * m, true); c1n += 1; if d1 { c1f += 1; } }
            }
            println!("CNF h={} M={} primes={:?} padc={} total={} sat={} unsat={} OK={} FAIL={} | max n={} min (n+1)/M={:.4} | control noref: {}/{} unsat became yes", h, m, ps, padc, tot, nsat, tot - nsat, ok, bad, maxn, minratio, c1f, c1n);
        }
        _ => panic!("mode"),
    }
}
