// D066_theoremF_fable: exact checks for Theorem F (A), the dyadic search (B), the barrier proposition (C).
// Exact integer arithmetic only (u128/i128 with checked operations, a small bignum for the sums of
// fractions in B). The only floating point is in the size table A2, which is labelled approximate.
// Usage: check_f [seed]
use std::cmp::Ordering;

fn gcd(mut a: u128, mut b: u128) -> u128 { while b != 0 { let t = a % b; a = b; b = t; } a }
fn cm(a: u128, b: u128) -> u128 { a.checked_mul(b).expect("u128 overflow (mul)") }
fn ca(a: u128, b: u128) -> u128 { a.checked_add(b).expect("u128 overflow (add)") }
fn phi(mut n: u128) -> u128 { let mut r = n; let mut p = 2; while p * p <= n { if n % p == 0 { while n % p == 0 { n /= p; } r -= r / p; } p += 1; } if n > 1 { r -= r / n; } r }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { // splitmix64
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

/// Exact decision of ML(V) >= a/d by the candidate times (s + a/d)/v of Section 2 of the paper.
fn decide_ml(vs: &[u128], a: u128, d: u128) -> bool {
    for &v in vs {
        let den = cm(v, d); let lo = cm(a, v); let hi = den - lo;
        for s in 0..v {
            let num = ca(cm(s, d), a);
            let mut ok = true;
            for &w in vs { let r = cm(num, w) % den; if r < lo || r > hi { ok = false; break; } }
            if ok { return true; }
        }
    }
    false
}

// ------------------------------------------------------------------ bignum (non-negative)
#[derive(Clone, PartialEq, Eq)]
struct Big(Vec<u64>);
impl Big {
    fn from_u128(x: u128) -> Big { let mut b = Big(vec![x as u64, (x >> 64) as u64]); b.trim(); b }
    fn trim(&mut self) { while let Some(&0) = self.0.last() { self.0.pop(); } }
    fn mul_u64(&self, m: u64) -> Big { let mut out = Vec::with_capacity(self.0.len() + 1); let mut c: u128 = 0;
        for &x in &self.0 { let t = (x as u128) * (m as u128) + c; out.push(t as u64); c = t >> 64; }
        if c > 0 { out.push(c as u64); } let mut b = Big(out); b.trim(); b }
    fn add(&self, o: &Big) -> Big { let n = self.0.len().max(o.0.len()); let mut out = Vec::with_capacity(n + 1); let mut c: u128 = 0;
        for i in 0..n { let t = (*self.0.get(i).unwrap_or(&0) as u128) + (*o.0.get(i).unwrap_or(&0) as u128) + c; out.push(t as u64); c = t >> 64; }
        if c > 0 { out.push(c as u64); } let mut b = Big(out); b.trim(); b }
    fn cmp(&self, o: &Big) -> Ordering { if self.0.len() != o.0.len() { return self.0.len().cmp(&o.0.len()); }
        for i in (0..self.0.len()).rev() { if self.0[i] != o.0[i] { return self.0[i].cmp(&o.0[i]); } } Ordering::Equal }
}

// ================================================================== PART A
fn sieve(n: usize) -> Vec<bool> { let mut s = vec![true; n + 1]; s[0] = false; if n >= 1 { s[1] = false; }
    let mut i = 2; while i * i <= n { if s[i] { let mut j = i * i; while j <= n { s[j] = false; j += i; } } i += 1; } s }

fn part_a1(sv: &[bool]) -> bool {
    println!("A1 prime supply: pi(2^(b+2)) - pi(2^b) >= 2^(b+1)/b  (exact count, sieve)");
    let mut all = true;
    for b in 2..=21usize { let lo = 1usize << b; let hi = 1usize << (b + 2);
        let cnt = (lo + 1..=hi).filter(|&x| sv[x]).count();
        let ok = cnt * b >= (1usize << (b + 1));
        if b >= 4 && !ok { all = false; }
        println!("  b={:2} primes in (2^b,2^(b+2)]={:8}  2^(b+1)/b={:10.1}  {}", b, cnt, (1u64 << (b + 1)) as f64 / b as f64, if ok { "ok" } else if b < 4 { "fails (b<4, outside the claim)" } else { "FAIL" }); }
    all
}

fn part_a2(sv: &[bool]) {
    println!("A2 size table for the block-grouped encoding (unpadded instance; logs in floating point, APPROXIMATE, table only)");
    println!("   k      nu   b   beta    pmax  log2(h)  sum log2 p   B=log2 maxV    B/nu   bound nu+2nu/b+b+2+2log2h   |Z|+|X| bound (m=(2nu)^k worst case, log2)");
    for &k in &[3u32, 4u32] { for e in [4u32, 6, 8, 10, 12, 14, 16, 18, 20] {
        let nu = 1u64 << e; let b = e as u64; // b = ceil(log2 nu) = e
        let beta = (nu + b - 1) / b;
        let mut ps: Vec<u64> = Vec::new(); let mut x = (1usize << b) + 1;
        while (ps.len() as u64) < beta { if sv[x] { ps.push(x as u64); } x += 1; }
        let pmax = *ps.last().unwrap();
        assert!(pmax <= 1u64 << (b + 2), "prime above 2^(b+2)");
        let slog: f64 = ps.iter().map(|&p| (p as f64).log2()).sum();
        let log2h = (k as f64) * (pmax as f64).log2() + 1.0; // h about pmax^k + 2 (plus the bounded search for h coprime to the primes)
        let bits = slog + 2.0 * log2h; // max V = K*L = (h-2) h prod p
        let bound = nu as f64 + 2.0 * nu as f64 / b as f64 + b as f64 + 2.0 + 2.0 * log2h;
        assert!(bits <= bound + 1e-6);
        // |X| <= sum (p_i - 1 - 2^b) + m 2^(bk); worst case m = (2nu+1)^k
        let unused: f64 = ps.iter().map(|&p| (p - 1 - (1u64 << b)) as f64).sum();
        let e_log = ((beta as f64) + unused + ((2 * nu + 1) as f64).powi(k as i32) * 2f64.powi((b * k as u64) as i32)).log2();
        println!("  {:2} {:7} {:3} {:6} {:7} {:8.1} {:11.1} {:13.1} {:7.4} {:12.1} {:28.1}", k, nu, b, beta, pmax, log2h, slog, bits, bits / nu as f64, bound, e_log);
    } }
}

struct Sys { h: u128, primes: Vec<u128>, z: Vec<u128>, x: Vec<(u128, u128)> }

fn check_system(s: &Sys) { // hypotheses of the paper's definition of a system
    let m = s.h - 1; assert!(s.h >= 5);
    for (i, &p) in s.primes.iter().enumerate() { assert!(phi(p) == p - 1, "not prime"); assert!(s.h % p != 0); for &q in &s.primes[..i] { assert!(p != q); } }
    for &p in &s.z { assert!(s.primes.contains(&p) && p <= m); }
    for &p in &s.primes { if m % p == 0 { assert!(s.z.contains(&p)); } }
    for &(r, q) in &s.x { assert!(q >= 2 && q <= m - 1, "modulus out of range"); assert!(gcd(r, q) == 1);
        let mut qq = q; for &p in &s.primes { if qq % p == 0 { qq /= p; assert!(qq % p != 0, "not squarefree"); } } assert!(qq == 1, "modulus not a product of the primes"); }
}

fn build_v(s: &Sys) -> Vec<u128> {
    let h = s.h; let m = h - 1; let k = h - 2; let mut l = h; for &p in &s.primes { l = cm(l, p); }
    let ml = cm(m, l); let mut v: Vec<u128> = Vec::new();
    for j in 1..=k { v.push(cm(j, l)); }
    let mut b = 2; while 2 * b < h { if gcd(b, h) == 1 { v.push(cm(b, ml) / h); } b += 1; }
    for ell in 2..h { if h % ell == 0 && phi(ell) == ell - 1 { v.push(ml / ell); } }
    for &p in &s.z { v.push(ml / p); }
    for &(r, q) in &s.x { let hq = h * q; let mut c = 1; let mut found = false;
        while c < hq { if (c * r) % q == 1 % q { found = true; break; } c += h; }
        assert!(found); assert!(ml % hq == 0); v.push(cm(c, ml / hq)); }
    v.sort(); v.dedup(); v
}

// 2-CNF (width 1 or 2) on 4 variables, 2 blocks of b = 2 variables, primes 5 and 7.
// clause = list of (var, sign) with sign true = positive literal.
fn encode(h: u128, clauses: &[Vec<(usize, bool)>], drop_unused: bool) -> Sys {
    let primes = vec![5u128, 7u128]; let bsz = 2usize;
    let mut x: Vec<(u128, u128)> = Vec::new();
    if !drop_unused { for &p in &primes { for r in (1u128 << bsz) + 1..p { x.push((r, p)); } } }
    for cl in clauses {
        let mut blocks: Vec<usize> = cl.iter().map(|&(v, _)| v / bsz).collect(); blocks.sort(); blocks.dedup();
        let q: u128 = blocks.iter().map(|&i| primes[i]).product();
        // enumerate joint assignments of the blocks touched
        let nb = blocks.len(); for code in 0..(1usize << (bsz * nb)) {
            let val = |var: usize| -> bool { let bi = blocks.iter().position(|&i| i == var / bsz).unwrap(); (code >> (bsz * bi + var % bsz)) & 1 == 1 };
            if cl.iter().all(|&(v, sg)| val(v) != sg) { // every literal false
                let mut r = 0; for cand in 0..q { if (0..nb).all(|bi| cand % primes[blocks[bi]] == (((code >> (bsz * bi)) & ((1 << bsz) - 1)) as u128) + 1) { r = cand; } }
                assert!(r != 0); x.push((r, q)); } } }
    x.sort(); x.dedup();
    Sys { h, primes: primes.clone(), z: primes, x }
}
fn sat_count(clauses: &[Vec<(usize, bool)>]) -> u32 { (0..16u32).filter(|a| clauses.iter().all(|cl| cl.iter().any(|&(v, sg)| ((a >> v) & 1 == 1) == sg))).count() as u32 }
fn sol_count(s: &Sys) -> u32 { let q: u128 = s.primes.iter().product(); (0..q).filter(|&x| s.z.iter().all(|&p| x % p != 0) && s.x.iter().all(|&(r, m)| x % m != r % m)).count() as u32 }

fn part_a3(rng: &mut Rng) -> bool {
    println!("A3 end-to-end: block-grouped encoding of 2-CNF on 4 variables (b=2, primes 5,7), V(S) built as in the paper, exact decision of ML");
    let mut all = true; let (mut nsat, mut nunsat) = (0, 0);
    let unsat_block2: Vec<Vec<(usize, bool)>> = vec![vec![(2, true), (3, true)], vec![(2, true), (3, false)], vec![(2, false), (3, true)], vec![(2, false), (3, false)]];
    let unsat_cross: Vec<Vec<(usize, bool)>> = vec![vec![(0, true), (2, true)], vec![(0, true), (2, false)], vec![(0, false), (3, true)], vec![(0, false), (3, false)]];
    for &h in &[37u128, 38u128] {
        let m = h - 1;
        let mut formulas: Vec<Vec<Vec<(usize, bool)>>> = vec![unsat_block2.clone(), unsat_cross.clone(), vec![vec![(0, true)]], vec![vec![(1, true)], vec![(1, false)]]];
        for _ in 0..22 { let mc = 3 + rng.below(8) as usize; let mut f = Vec::new();
            for _ in 0..mc { let w = 1 + rng.below(4).min(1) as usize; let a = rng.below(4) as usize; let mut cl = vec![(a, rng.below(2) == 1)];
                if w == 2 { let mut b2 = rng.below(4) as usize; while b2 == a { b2 = rng.below(4) as usize; } cl.push((b2, rng.below(2) == 1)); } f.push(cl); }
            formulas.push(f); }
        for (idx, f) in formulas.iter().enumerate() {
            let s = encode(h, f, false); check_system(&s);
            let sc = sat_count(f); let so = sol_count(&s);
            let v = build_v(&s);
            let yes_m = decide_ml(&v, 1, m); let yes_star = decide_ml(&v, m * m - 1, m * m * m);
            let sat = sc > 0; if sat { nsat += 1 } else { nunsat += 1 }
            let ok = sc == so && yes_m == sat && yes_star == sat;
            if !ok { all = false; }
            println!("  h={} formula {:2}: clauses={:2} sat_assignments={:2} system_solutions(mod 35)={:2} |X|={:2} |V|={:3} maxV={} ML>=1/M:{} ML>=delta*:{} {}", h, idx, f.len(), sc, so, s.x.len(), v.len(), v.last().unwrap(), yes_m, yes_star, if ok { "ok" } else { "MISMATCH" });
        }
    }
    println!("  A3 totals: satisfiable {} unsatisfiable {}", nsat, nunsat);
    // control that must fail: drop the exclusion of the unused residues 5,6 mod 7
    let s = encode(37, &unsat_block2, true); check_system(&s); let v = build_v(&s);
    let yes = decide_ml(&v, 1, 36);
    println!("  A3 CONTROL (unused residues NOT excluded, unsatisfiable formula): ML>=1/M = {}  -> {}", yes, if yes { "control fails as it must (a false yes appears)" } else { "CONTROL DID NOT FAIL" });
    all && yes && nsat > 0 && nunsat > 0
}

// ================================================================== PART B
// N_v(A; j) = v q 2^j |B_v cap [0, A/2^j)|, B_v = {t: ||tv|| < p/q}.   variant: remove the arc of B_v around 0 (mod 1).
fn nscaled(v: u128, a: u128, j: u32, p: u128, q: u128, variant: bool, wrong: bool) -> u128 {
    let tj = 1u128 << j; let va = cm(v, a); let fl = va >> j; let r = va & (tj - 1);
    let mut n = cm(cm(2 * p, fl), tj);
    n = ca(n, cm(r, q).min(cm(p, tj)));
    if !wrong && cm(r, q) > cm(q - p, tj) { n = ca(n, cm(r, q) - cm(q - p, tj)); }
    if variant { let aqv = cm(cm(a, q), v); let mut sub = aqv.min(cm(p, tj));
        let top = ca(aqv, cm(p, tj)); let full = cm(cm(q, v), tj); if top > full { sub = ca(sub, top - full); }
        n -= sub; }
    n
}
fn ndirect(v: u128, a: u128, j: u32, p: u128, q: u128) -> u128 { // sum over the arcs, scaled by v q 2^j
    let tj = 1i128 << j; let x = (a * q * v) as i128; let mut tot: i128 = 0;
    for s in 0..=(v as i128) { let lo = (s * q as i128 - p as i128) * tj; let hi = (s * q as i128 + p as i128) * tj;
        let l = lo.max(0); let r = hi.min(x); if r > l { tot += r - l; } }
    tot as u128
}
/// The algorithm of Proposition S. Returns Ok((num, den, steps)) with t = num/den good, or Err(reason).
fn dyadic_search(vs: &[u128], p: u128, q: u128, variant: bool) -> Result<(u128, u128, u32), String> {
    let n = vs.len(); let vmax = *vs.iter().max().unwrap(); let vmin = *vs.iter().min().unwrap();
    let mut jj = 0u32; while (1u128 << jj) < 2 * vmax { jj += 1; }
    let mut prodall = Big::from_u128(q); for &v in vs { prodall = prodall.mul_u64(v as u64); }
    let term = |i: usize, dn: u128| -> Big { let mut b = Big::from_u128(dn); for (k, &w) in vs.iter().enumerate() { if k != i { b = b.mul_u64(w as u64); } } b };
    let mut a: u128 = 0;
    for j in 1..=jj {
        let (xl, xm, xr) = (2 * a, 2 * a + 1, 2 * a + 2);
        let mut sl = Big(vec![]); let mut sr = Big(vec![]);
        for i in 0..n { let var = variant && vs[i] != vmin;
            let nl = nscaled(vs[i], xl, j, p, q, var, false); let nm = nscaled(vs[i], xm, j, p, q, var, false); let nr = nscaled(vs[i], xr, j, p, q, var, false);
            if nm < nl || nr < nm { return Err("measure not monotone".into()); }
            sl = sl.add(&term(i, nm - nl)); sr = sr.add(&term(i, nr - nm)); }
        let (chosen, s) = if sl.cmp(&sr) != Ordering::Greater { (xl, sl) } else { (xm, sr) };
        if s.cmp(&prodall) != Ordering::Less { return Err(format!("invariant sum < |I| violated at depth {}", j)); }
        a = chosen;
    }
    // final step: I = [a/2^J, (a+1)/2^J); candidates: left end, and right ends (s+delta)/v of arcs inside I
    let tj = 1u128 << jj;
    let good = |num: u128, den: u128| -> bool { vs.iter().all(|&w| { let r = cm(num, w) % den; cm(r.min(den - r), q) >= cm(p, den) }) };
    let mut cands: Vec<(u128, u128)> = vec![(a, tj)];
    for &v in vs { // s with a/2^J <= (s q + p)/(q v) < (a+1)/2^J
        let lhs = (cm(cm(v, a), q)) as i128 - (cm(p, tj)) as i128; let d = cm(q, tj) as i128;
        let s0 = lhs.div_euclid(d) + if lhs.rem_euclid(d) != 0 { 1 } else { 0 };
        for s in s0..s0 + 2 { if s < 0 { continue; } let num = ca(cm(s as u128, q), p); let den = cm(q, v);
            if cm(num, tj) >= cm(a, den) && cm(num, tj) < cm(a + 1, den) { cands.push((num, den)); } } }
    // least candidate that is good (compare fractions exactly)
    cands.sort_by(|x, y| cm(x.0, y.1).cmp(&cm(y.0, x.1)));
    for &(num, den) in &cands { if good(num, den) { return Ok((num, den, jj)); } }
    Err("no candidate in the final interval is good".into())
}

fn part_b(rng: &mut Rng) -> bool {
    println!("B dyadic search (method of conditional expectations)");
    let mut all = true;
    // B1: closed form against direct arc sums
    let mut cnt = 0u64; let mut bad = 0u64; let mut wrongdet = 0u64;
    for _ in 0..4000 { let v = 1 + rng.below(60) as u128; let j = 1 + rng.below(8) as u32; let a = rng.below((1u64 << j) + 1) as u128;
        let q = 4 + rng.below(60) as u128; let p = 1 + rng.below((q / 2) as u64) as u128; if 2 * p > q { continue; }
        let d = ndirect(v, a, j, p, q); cnt += 1;
        if nscaled(v, a, j, p, q, false, false) != d { bad += 1; }
        if nscaled(v, a, j, p, q, false, true) != d { wrongdet += 1; } }
    println!("  B1 closed form of |B_v cap [0,x)| vs direct sum over arcs: {} cases, {} mismatches; CONTROL (formula without the last term): {} mismatches detected {}", cnt, bad, wrongdet, if wrongdet > 0 { "(control fails as it must)" } else { "CONTROL DID NOT FAIL" });
    if bad != 0 || wrongdet == 0 { all = false; }
    // B2: small instances, strict regime delta < 1/(2n), cross-check with the exact decision
    let (mut ok2, mut tot2) = (0, 0);
    for _ in 0..3000 { let n = 2 + rng.below(5) as usize; let mut vs: Vec<u128> = Vec::new(); while vs.len() < n { let v = 1 + rng.below(80) as u128; if !vs.contains(&v) { vs.push(v); } }
        let q = (2 * n as u128) * (1 + rng.below(40) as u128) + rng.below(7) as u128; let mut p = q / (2 * n as u128); if p * 2 * n as u128 == q { p -= 1; } if p == 0 { continue; }
        tot2 += 1;
        match dyadic_search(&vs, p, q, false) { Ok((num, den, _)) => { let g = vs.iter().all(|&w| { let r = (num * w) % den; r.min(den - r) * q >= p * den }); let dec = decide_ml(&vs, p, q); if g && dec { ok2 += 1; } else { println!("  B2 BAD {:?} {}/{}", vs, p, q); } }
            Err(e) => { println!("  B2 FAIL {:?} {}/{}: {}", vs, p, q, e); } } }
    println!("  B2 small instances (n<=6, v<=80, largest p/q < 1/(2n)): {}/{} good times found, verified exactly, brute-force decision agrees", ok2, tot2);
    if ok2 != tot2 { all = false; }
    // B3: large speeds (up to 2^40), n up to 8; validity verified exactly
    let (mut ok3, mut tot3, mut maxsteps) = (0, 0, 0);
    for _ in 0..2000 { let n = 2 + rng.below(7) as usize; let mut vs: Vec<u128> = Vec::new(); while vs.len() < n { let bits = 1 + rng.below(40); let v = 1 + (rng.next() % (1u64 << bits)) as u128; if !vs.contains(&v) { vs.push(v); } }
        let q = (2 * n as u128) * (1 + rng.below(200) as u128) + rng.below(5) as u128; let mut p = q / (2 * n as u128); if p * 2 * n as u128 == q { p -= 1; } if p == 0 { continue; }
        tot3 += 1;
        match dyadic_search(&vs, p, q, false) { Ok((num, den, st)) => { let g = vs.iter().all(|&w| { let r = cm(num, w) % den; cm(r.min(den - r), q) >= cm(p, den) }); if g { ok3 += 1; maxsteps = maxsteps.max(st); } else { println!("  B3 BAD"); } }
            Err(e) => { println!("  B3 FAIL {:?} {}/{}: {}", vs, p, q, e); } } }
    println!("  B3 large instances (n<=8, v<2^40): {}/{} good times found and verified exactly; max halving steps {}", ok3, tot3, maxsteps);
    if ok3 != tot3 { all = false; }
    // B4: variant at delta = 1/(2n) exactly (arc at 0 counted once)
    let (mut ok4, mut tot4, mut plainfail) = (0, 0, 0);
    for it in 0..3000 { let n = 2 + rng.below(6) as usize; let mut vs: Vec<u128> = Vec::new(); let big = it % 2 == 0;
        while vs.len() < n { let v = if big { 1 + (rng.next() % (1u64 << (1 + rng.below(40)))) as u128 } else { 1 + rng.below(50) as u128 }; if !vs.contains(&v) { vs.push(v); } }
        tot4 += 1; let (p, q) = (1u128, 2 * n as u128);
        if dyadic_search(&vs, p, q, false).is_err() { plainfail += 1; }
        match dyadic_search(&vs, p, q, true) { Ok((num, den, _)) => { let g = vs.iter().all(|&w| { let r = cm(num, w) % den; cm(r.min(den - r), q) >= cm(p, den) }); if g { ok4 += 1; } else { println!("  B4 BAD"); } }
            Err(e) => { println!("  B4 FAIL {:?}: {}", vs, e); } } }
    println!("  B4 variant at delta = 1/(2n) exactly: {}/{} good times found and verified; CONTROL: the plain estimator (sum = |I| at the start) is refused in {}/{} cases, as it must be", ok4, tot4, plainfail, tot4);
    if ok4 != tot4 || plainfail != tot4 { all = false; }
    // B5 control that must fail: delta above ML(V)
    let c1 = dyadic_search(&[1, 2, 3], 26, 100, false); let c2 = dyadic_search(&[1, 2, 3, 4, 5], 17, 100, true);
    println!("  B5 CONTROL V={{1,2,3}}, delta=0.26 > ML=1/4: {:?}; V={{1..5}}, delta=0.17 > ML=1/6 (variant): {:?}", c1.as_ref().err(), c2.as_ref().err());
    if c1.is_ok() || c2.is_ok() { all = false; println!("  B5 CONTROL DID NOT FAIL"); }
    all
}

// ================================================================== PART C
fn ucount(m: u128, mm: u128) -> u128 { // units rho mod m with least absolute residue |rho| < m/M
    let mut c = 0; for rho in 1..m { let ab = rho.min(m - rho); if gcd(rho, m) == 1 && ab * mm < m { c += 1; } } c }

fn part_c(rng: &mut Rng) -> bool {
    println!("C barrier proposition");
    let mut all = true;
    let (mut tot, mut hyp, mut hyp_ok, mut cnt_bad, mut nohyp, mut nohyp_no, mut simple, mut simple_viol) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    for _ in 0..6000 {
        let mm = 3 + rng.below(9) as u128; let k = mm - 1; let l = 1 + rng.below(40) as u128; let ml = mm * l;
        let nw = 1 + rng.below(7) as usize; let mut w: Vec<u128> = Vec::new(); let mut guard = 0;
        while w.len() < nw && guard < 1000 { guard += 1;
            // half of the time draw speeds of the special shape j*ML/m' for a divisor m' of ML (large gcd), else generic
            let x = if rng.below(2) == 0 { let mut d = 1 + rng.below(ml as u64) as u128; while ml % d != 0 { d = 1 + rng.below(ml as u64) as u128; } d * (1 + rng.below(3 * (ml / d) as u64) as u128) } else { 1 + rng.below(3 * ml as u64) as u128 };
            if x % ml == 0 || w.contains(&x) || (x % l == 0 && x / l <= k) { continue; } w.push(x); }
        if w.is_empty() { continue; }
        tot += 1; let phiml = phi(ml);
        // exact sum of U/phi(m_w) as a fraction num/den ; and of m_w/phi(m_w)
        let (mut num, mut den) = (0u128, 1u128); let (mut num2, mut den2) = (0u128, 1u128); let mut expected_bad: Vec<u128> = Vec::new();
        for &x in &w { let m = ml / gcd(x, ml);
            if m > mm { let u = ucount(m, mm); let f = phi(m); assert!(u <= 2 * ((m + mm - 1) / mm - 1));
                num = ca(cm(num, f), cm(u, den)); den = cm(den, f); let g = gcd(num, den); num /= g; den /= g;
                num2 = ca(cm(num2, f), cm(m, den2)); den2 = cm(den2, f); let g2 = gcd(num2, den2); num2 /= g2; den2 /= g2;
                expected_bad.push(u * (phiml / f)); assert!(phiml % f == 0); } else { expected_bad.push(0); } }
        // counting claim, per speed: number of units s mod ML with ||s w/(ML)|| < 1/M
        let mut good_unit = false;
        let mut per = vec![0u128; w.len()];
        for s in 1..ml { if gcd(s, ml) != 1 { continue; } let mut g = true;
            for (i, &x) in w.iter().enumerate() { let r = (s * x) % ml; let ab = r.min(ml - r); if ab * mm < ml { per[i] += 1; g = false; } }
            for j in 1..=k { let r = (s * j) % mm; assert!(r != 0); }
            if g { good_unit = true; } }
        if per != expected_bad { cnt_bad += 1; }
        let mut v: Vec<u128> = (1..=k).map(|j| j * l).collect(); v.extend(w.iter().cloned()); v.sort(); v.dedup();
        let lonely = decide_ml(&v, 1, mm);
        assert!(!decide_ml(&v, cm(mm, 1000) + 1, cm(cm(mm, mm), 1000)) , "ML(V) > 1/M with a clock: impossible"); // threshold 1/M + 1/(1000 M^2)
        if num < den { hyp += 1; if good_unit && lonely { hyp_ok += 1; } else { println!("  C VIOLATION M={} L={} W={:?}", mm, l, w); } }
        else { nohyp += 1; if !lonely { nohyp_no += 1; } }
        if num2 * 2 <= mm * den2 { simple += 1; if !(num < den) { simple_viol += 1; } }
    }
    println!("  C1 random instances (M in 3..11, L<=40, |W|<=7): {} ; counting identity #bad units = U(m_w,M) phi(ML)/phi(m_w) violated in {} ; hypothesis sum<1 holds in {} of which a good unit exists and ML(V)=1/M (exact decision) in {} ; hypothesis fails in {} of which ML(V)<1/M in {}", tot, cnt_bad, hyp, hyp_ok, nohyp, nohyp_no);
    println!("  C1 simple form (sum m_w/phi(m_w) <= M/2) holds in {} instances, of which it fails to imply sum<1 in {}", simple, simple_viol);
    if cnt_bad != 0 || hyp != hyp_ok || simple_viol != 0 || hyp == 0 || nohyp_no == 0 { all = false; }
    // C2 sharpness / control: h prime, L = h, W = {b M L/h : 1 <= b < h/2}: sum = 1 exactly and ML(V) < 1/M;  without b = 1: sum = 1 - 2/phi(h), ML = 1/M
    for &h in &[5u128, 7, 11, 13, 17] { let mm = h - 1; let k = h - 2; let l = h; let ml = mm * l;
        for &with_one in &[true, false] {
            let mut v: Vec<u128> = (1..=k).map(|j| j * l).collect(); let (mut num, mut den) = (0u128, 1u128);
            let mut b = if with_one { 1 } else { 2 }; while 2 * b < h { let x = b * ml / h; let m = ml / gcd(x, ml); assert!(m == h); let u = ucount(m, mm); let f = phi(m);
                num = num * f + u * den; den *= f; let g = gcd(num, den); num /= g; den /= g; v.push(x); b += 1; }
            v.sort(); v.dedup(); let lonely = decide_ml(&v, 1, mm);
            println!("  C2 h={:2} M={:2} W = reference speeds b in [{},h/2): sum U/phi = {}/{}  ML(V)>=1/M: {}  {}", h, mm, if with_one { 1 } else { 2 }, num, den, lonely,
                if with_one { if num == den && !lonely { "equality case, not lonely: the bound 1 is sharp (CONTROL 'sum<=1 suffices' fails as it must)" } else { "UNEXPECTED" } } else { if num < den && lonely { "ok" } else { "UNEXPECTED" } });
            if with_one && !(num == den && !lonely) { all = false; } if !with_one && !(num < den && lonely) { all = false; }
        } }
    all
}

fn main() {
    let seed: u64 = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(20261222);
    let mut rng = Rng(seed); println!("seed {}", seed);
    let sv = sieve(1 << 23);
    let a1 = part_a1(&sv); part_a2(&sv); let a3 = part_a3(&mut rng);
    let b = part_b(&mut rng); let c = part_c(&mut rng);
    println!("SUMMARY A1 {} A3 {} B {} C {}", a1, a3, b, c);
    println!("{}", if a1 && a3 && b && c { "ALL CHECKS PASS" } else { "SOME CHECK FAILED" });
}
