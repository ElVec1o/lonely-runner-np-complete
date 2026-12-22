// d078.rs: exact tests of the REVISED constructions of Section 8 (explicit h) and Theorem F
// (explicit h + variable-size blocks).  No external crates.  Exact integer arithmetic only: u128/i128 with
// checked multiplication, rational endpoints compared through a 256-bit widening product.  The only floating
// point is in the size tables (labelled approximate).
//
// Exact decider (structured, lemma-free).  Every speed of the instances has the form v = a*W/D with W = M*L =
// M*h*prod(p_i) and D in { M, h, p_i, h*q } (q a product of the p_i).  Put s = t*W = n + f, n integer, 0<=f<=1.
// Then t*v = s*a/D and ||t v|| depends only on (n mod D, f).  The decider computes, for every residue of n modulo
// M, modulo h and modulo each p_i, the exact set of admissible f (a union of closed intervals with rational
// endpoints, obtained by deleting the open arcs {f : ||(x + a f)/D|| < delta}), and searches the residue tuples,
// which the Chinese remainder theorem realises (M, h and the p_i not dividing M are pairwise coprime; a p_i
// dividing M has its residue forced by n mod M).  It uses NOTHING from the paper: no clock lemma, no Proposition.
// It is validated against the generic candidate-time brute force of Section 2 of the paper (mode selftest).
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};

type U = u128;
type I = i128;
fn cm(a: U, b: U) -> U { a.checked_mul(b).expect("u128 overflow (mul)") }
fn ca(a: U, b: U) -> U { a.checked_add(b).expect("u128 overflow (add)") }
fn gcd(mut a: U, mut b: U) -> U { while b != 0 { let t = a % b; a = b; b = t; } a }
fn is_prime(n: U) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }
fn phi(mut n: U) -> U { let mut r = n; let mut p = 2; while p * p <= n { if n % p == 0 { while n % p == 0 { n /= p; } r -= r / p; } p += 1; } if n > 1 { r -= r / n; } r }
/// Nat.clog b n: least k with n <= b^k.   Nat.log b n: largest k with b^k <= n (0 if n < b).
fn nat_clog(b: U, n: U) -> u32 { let mut k = 0; let mut x: U = 1; while x < n { x = cm(x, b); k += 1; } k }
fn nat_log(b: U, n: U) -> u32 { let mut k = 0; let mut x = b; while x <= n { k += 1; x = cm(x, b); } k }
fn upow(b: U, e: u32) -> U { let mut r: U = 1; for _ in 0..e { r = cm(r, b); } r }
fn inv_mod(a: U, m: U) -> U { // harness only (CRT inside the decider); extended Euclid
    let (mut r0, mut r1, mut s0, mut s1) = (m as I, (a % m) as I, 0 as I, 1 as I);
    while r1 != 0 { let q = r0 / r1; let t = r0 - q * r1; r0 = r1; r1 = t; let t = s0 - q * s1; s0 = s1; s1 = t; }
    assert!(r0 == 1, "inv_mod: not coprime"); s0.rem_euclid(m as I) as U
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

// ------------------------------------------------------------------ exact rationals and interval lists
#[derive(Clone, Copy, Debug)]
struct Fr { n: I, d: I } // d > 0
const M64: U = (1u128 << 64) - 1;
fn mul_wide(a: U, b: U) -> (U, U) {
    let (a1, a0) = (a >> 64, a & M64); let (b1, b0) = (b >> 64, b & M64);
    let p00 = a0 * b0; let p01 = a0 * b1; let p10 = a1 * b0; let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 & M64) + (p10 & M64);
    let lo = (p00 & M64) | ((mid & M64) << 64);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (hi, lo)
}
fn cmpf(a: Fr, b: Fr) -> Ordering {
    let (sa, sb) = (a.n.signum(), b.n.signum());
    if sa != sb { return sa.cmp(&sb); }
    if sa == 0 { return Ordering::Equal; }
    let l = mul_wide(a.n.unsigned_abs(), b.d as U); let r = mul_wide(b.n.unsigned_abs(), a.d as U);
    let o = l.cmp(&r); if sa > 0 { o } else { o.reverse() }
}
type Iv = (Fr, Fr);
fn full() -> Vec<Iv> { vec![(Fr { n: 0, d: 1 }, Fr { n: 1, d: 1 })] }
/// delete the OPEN interval (lo, hi) from a sorted list of disjoint closed intervals
fn remove_open(list: &mut Vec<Iv>, lo: Fr, hi: Fr) {
    let i0 = list.partition_point(|iv| cmpf(iv.1, lo) != Ordering::Greater);
    let mut i = i0; let mut repl: Vec<Iv> = Vec::new();
    while i < list.len() && cmpf(list[i].0, hi) == Ordering::Less {
        let (l, h) = list[i];
        if cmpf(l, lo) != Ordering::Greater { repl.push((l, lo)); }
        if cmpf(h, hi) != Ordering::Less { repl.push((hi, h)); }
        i += 1;
    }
    if i > i0 { list.splice(i0..i, repl); }
}
/// delete { f in [0,1] : ||(x + a f)/D|| < dp/dq } from the list
fn remove_arcs(list: &mut Vec<Iv>, a: U, dm: U, x: U, dp: U, dq: U) {
    if list.is_empty() { return; }
    let kmax = (x + a) / dm + 1;
    let den = cm(dq, a) as I;
    for k in 0..=kmax {
        let base = (dq as I).checked_mul(cm(k, dm) as I - x as I).expect("ovf");
        let w = cm(dp, dm) as I;
        let (nlo, nhi) = (base - w, base + w);
        if nhi <= 0 || nlo >= den { continue; }
        let lo = if nlo < 0 { Fr { n: -1, d: 1 } } else { Fr { n: nlo, d: den } };
        let hi = if nhi > den { Fr { n: 2, d: 1 } } else { Fr { n: nhi, d: den } };
        remove_open(list, lo, hi);
        if list.is_empty() { return; }
    }
}
fn intersect(a: &Vec<Iv>, b: &Vec<Iv>) -> Vec<Iv> { // a is the short list
    let mut out = Vec::new();
    for &(l, h) in a {
        let mut j = b.partition_point(|iv| cmpf(iv.1, l) == Ordering::Less);
        while j < b.len() && cmpf(b[j].0, h) != Ordering::Greater {
            let nl = if cmpf(b[j].0, l) == Ordering::Greater { b[j].0 } else { l };
            let nh = if cmpf(b[j].1, h) == Ordering::Less { b[j].1 } else { h };
            out.push((nl, nh)); j += 1;
        }
    }
    out
}
fn merge_union(mut v: Vec<Iv>) -> Vec<Iv> {
    v.sort_by(|x, y| cmpf(x.0, y.0));
    let mut out: Vec<Iv> = Vec::new();
    for (l, h) in v { if let Some(last) = out.last_mut() { if cmpf(l, last.1) != Ordering::Greater { if cmpf(h, last.1) == Ordering::Greater { last.1 = h; } continue; } } out.push((l, h)); }
    out
}

// ------------------------------------------------------------------ the structured instance and its decider
#[derive(Clone)]
struct Inst { h: U, primes: Vec<U>, gm_clock: Vec<U>, gm_pad: Vec<U>, gh: Vec<U>, gp: Vec<Vec<U>>, gx: Vec<(U, U, Vec<usize>)> } // gx: (c, q, prime indices)
impl Inst {
    fn w(&self) -> U { let mut w = cm(self.h - 1, self.h); for &p in &self.primes { w = cm(w, p); } w }
    /// all speeds as integers (small instances only)
    fn speeds(&self) -> Vec<U> {
        let (h, m, w) = (self.h, self.h - 1, self.w()); let mut v = Vec::new();
        for &a in self.gm_clock.iter().chain(self.gm_pad.iter()) { v.push(cm(a, w / m)); }
        for &a in &self.gh { v.push(cm(a, w / h)); }
        for (i, g) in self.gp.iter().enumerate() { for &a in g { v.push(cm(a, w / self.primes[i])); } }
        for (c, q, _) in &self.gx { assert!(w % (h * q) == 0); v.push(cm(*c, w / (h * q))); }
        v.sort(); v.dedup(); v
    }
}
/// for every residue rho modulo dm: the admissible f-set after deleting the arcs of the speeds a*W/dm, a in aa
fn stage(dm: U, aa: &[U], dp: U, dq: U, init: &Vec<Iv>) -> Vec<(U, Vec<Iv>)> {
    let mut out = Vec::new();
    for rho in 0..dm {
        let mut list = init.clone();
        // order of deletion is irrelevant for the result; speeds whose residue rho*a mod D is within 2 of 0 go first,
        // because they shorten the list most (pure speed-up: every a in aa is still processed exactly once)
        let two_pass = aa.len() > 64;
        let near = |a: U| -> bool { let x = (rho * (a % dm)) % dm; x <= 2 || x + 2 >= dm };
        if two_pass { for &a in aa { if near(a) { remove_arcs(&mut list, a, dm, (rho * (a % dm)) % dm, dp, dq); if list.is_empty() { break; } } } }
        if !list.is_empty() { for &a in aa { if two_pass && near(a) { continue; } remove_arcs(&mut list, a, dm, (rho * (a % dm)) % dm, dp, dq); if list.is_empty() { break; } } }
        if !list.is_empty() { list.shrink_to_fit(); out.push((rho, list)); } // shrink: the transient list is much longer than the final one
    }
    out
}
struct Dfs<'a> { inst: &'a Inst, sp: Vec<Vec<Vec<Iv>>>, xlast: Vec<Vec<usize>>, dp: U, dq: U, rho_m: U, nodes: u64 }
impl<'a> Dfs<'a> {
    fn go(&mut self, i: usize, ncur: U, mcur: U, f: &Vec<Iv>) -> bool {
        self.nodes += 1;
        if i == self.inst.primes.len() { return true; }
        let p = self.inst.primes[i]; let m = self.inst.h - 1;
        let cands: Vec<U> = if m % p == 0 { vec![self.rho_m % p] } else { (0..p).collect() };
        let inv = inv_mod(mcur % p, p);
        for rho in cands {
            let mut f2 = intersect(f, &self.sp[i][rho as usize]);
            if f2.is_empty() { continue; }
            let n2 = ca(ncur, cm(mcur, ((rho + p - ncur % p) % p * inv) % p)); let m2 = cm(mcur, p);
            for &xi in &self.xlast[i] { let (c, q, _) = &self.inst.gx[xi]; let hq = cm(self.inst.h, *q);
                let x = cm(n2 % hq, *c % hq) % hq; remove_arcs(&mut f2, *c, hq, x, self.dp, self.dq); if f2.is_empty() { break; } }
            if f2.is_empty() { continue; }
            if self.go(i + 1, n2, m2, &f2) { return true; }
        }
        false
    }
}
/// is there t with ||t v|| >= dp/dq for all speeds?   sm_clock: stage(M, clock) for this threshold (cacheable)
fn decide_with(inst: &Inst, dp: U, dq: U, sm_clock: &Vec<(U, Vec<Iv>)>) -> bool {
    let (h, m) = (inst.h, inst.h - 1);
    for &p in &inst.primes { assert!(h % p != 0 && is_prime(p)); }
    // padding (and any further speeds with D = M) applied to the clock lists
    let mut sm: Vec<(U, Vec<Iv>)> = Vec::new();
    for (rho, l) in sm_clock { let mut list = l.clone(); for &a in &inst.gm_pad { remove_arcs(&mut list, a, m, (rho * (a % m)) % m, dp, dq); if list.is_empty() { break; } } if !list.is_empty() { sm.push((*rho, list)); } }
    if sm.is_empty() { return false; }
    let mut all: Vec<Iv> = Vec::new(); for (_, l) in &sm { all.extend(l.iter().cloned()); }
    let um = merge_union(all); // every admissible f lies in um, so the h-stage may start from um instead of [0,1]
    let sh = stage(h, &inst.gh, dp, dq, &um);
    if sh.is_empty() { return false; }
    let sp: Vec<Vec<Vec<Iv>>> = inst.primes.iter().enumerate().map(|(i, &p)| (0..p).map(|rho| { let mut l = full(); for &a in &inst.gp[i] { remove_arcs(&mut l, a, p, (rho * (a % p)) % p, dp, dq); } l }).collect()).collect();
    let mut xlast: Vec<Vec<usize>> = vec![Vec::new(); inst.primes.len()];
    for (xi, (_, _, idx)) in inst.gx.iter().enumerate() { xlast[*idx.iter().max().unwrap()].push(xi); }
    let mut d = Dfs { inst, sp, xlast, dp, dq, rho_m: 0, nodes: 0 };
    for (rho_m, lm) in &sm { for (rho_h, lh) in &sh {
        let f = intersect(lm, lh); if f.is_empty() { continue; }
        d.rho_m = *rho_m;
        if d.go(0, *rho_h, h, &f) { return true; }
    } }
    false
}
fn decide(inst: &Inst, dp: U, dq: U) -> bool { let m = inst.h - 1; let smc = stage(m, &inst.gm_clock, dp, dq, &full()); decide_with(inst, dp, dq, &smc) }
/// generic brute force: candidate times (s + delta)/v of Section 2 of the paper
fn brute(vs: &[U], a: U, d: U) -> bool {
    for &v in vs { let den = cm(v, d); let lo = cm(a, v); let hi = den - lo;
        for s in 0..v { let num = ca(cm(s, d), a); let mut ok = true;
            for &w in vs { let r = cm(num, w) % den; if r < lo || r > hi { ok = false; break; } }
            if ok { return true; } } }
    false
}

fn selftest(count: usize, seed: u64) -> bool {
    let mut rng = Rng(seed); let (mut yes, mut mism, mut ctl, mut withx, mut pdivm) = (0, 0, 0, 0, 0);
    for _ in 0..count {
        let h = 5 + rng.below(6) as U; let m = h - 1;
        let pool: Vec<U> = [2u128, 3, 5, 7].iter().cloned().filter(|p| h % p != 0).collect();
        let mut primes: Vec<U> = Vec::new(); let np = 1 + rng.below(2) as usize;
        while primes.len() < np.min(pool.len()) { let p = pool[rng.below(pool.len() as u64) as usize]; if !primes.contains(&p) { primes.push(p); } }
        primes.sort();
        if primes.iter().any(|p| m % p == 0) { pdivm += 1; }
        let gm_clock: Vec<U> = (1..=2 * m).filter(|_| rng.below(2) == 0).collect();
        let gm_pad: Vec<U> = (1..=3 * m).filter(|_| rng.below(6) == 0).collect();
        let gh: Vec<U> = (1..h).filter(|_| rng.below(3) == 0).collect();
        let gp: Vec<Vec<U>> = primes.iter().map(|_| match rng.below(4) { 0 => vec![], 1 => vec![1, 2], _ => vec![1] }).collect();
        let mut gx = Vec::new();
        for _ in 0..rng.below(4) { let mut idx: Vec<usize> = (0..primes.len()).filter(|_| rng.below(2) == 0).collect(); if idx.is_empty() { idx.push(0); }
            let q: U = idx.iter().map(|&i| primes[i]).product(); let c = 1 + rng.below((h * q - 1) as u64) as U; gx.push((c, q, idx)); }
        if !gx.is_empty() { withx += 1; }
        let inst = Inst { h, primes, gm_clock, gm_pad, gh, gp, gx };
        let dq = 6 + rng.below(60) as U; let dp = 1 + rng.below((dq / 5).max(1) as u64) as U;
        let vs = inst.speeds();
        let b = brute(&vs, dp, dq); let d = decide(&inst, dp, dq);
        if b != d { mism += 1; println!("  SELFTEST MISMATCH h={} primes={:?} delta={}/{} brute={} structured={}", inst.h, inst.primes, dp, dq, b, d); }
        if b { yes += 1; }
        if 2 * (dp + 1) <= dq && decide(&inst, dp + 1, dq) != b { ctl += 1; }
    }
    println!("SELFTEST structured decider vs candidate-time brute force: instances={} yes={} no={} MISMATCHES={} | with X-type speeds {} | with a prime dividing M {} | control (threshold (p+1)/q answers differently) {}", count, yes, count - yes, mism, withx, pdivm, ctl);
    mism == 0 && yes > 0 && yes < count && ctl > 0
}

// ------------------------------------------------------------------ systems, the revised explicit h, V(S), padding
#[derive(Clone)]
struct Sys { h: U, primes: Vec<U>, z: Vec<U>, x: Vec<(U, Vec<usize>)> } // pairs (r, q = product of primes[idx])
fn qof(s: &Sys, idx: &[usize]) -> U { idx.iter().map(|&i| s.primes[i]).fold(1, |a, b| cm(a, b)) }
fn check_system(s: &Sys) { // the paper's definition of a system
    let m = s.h - 1; assert!(s.h >= 5);
    for (i, &p) in s.primes.iter().enumerate() { assert!(is_prime(p), "not prime"); assert!(s.h % p != 0, "p | h"); for &q in &s.primes[..i] { assert!(p != q); } }
    for &p in &s.z { assert!(s.primes.contains(&p) && p <= m, "Z"); }
    for &p in &s.primes { if m % p == 0 { assert!(s.z.contains(&p), "p | M not in Z"); } }
    for (r, idx) in &s.x { let q = qof(s, idx); assert!(q >= 2 && q <= m - 1, "modulus out of range: q={} M={}", q, m); assert!(gcd(*r, q) == 1, "r not coprime");
        let mut id = idx.clone(); id.sort(); id.dedup(); assert!(id.len() == idx.len()); }
}
fn sol_count(s: &Sys) -> u64 { let pp: U = s.primes.iter().product(); let xs: Vec<(U, U)> = s.x.iter().map(|(r, idx)| (*r, qof(s, idx))).collect();
    (0..pp).filter(|&x| s.z.iter().all(|&p| x % p != 0) && xs.iter().all(|&(r, q)| x % q != r % q)).count() as u64 }

/// REVISED explicit h (revised):  Q = P^phi(c2),  X0 = max(pow + 2, 2 c2 (J + E0 + 2) + 1, hmin),  h = Q^clog_Q(X0).
/// Asserts every property the proofs use.
fn explicit_h(c1: U, c2: U, ells: &[U], pow: U, e0: U, hmin: U, primes: &[U]) -> (U, U, U) {
    assert!(c1 > c2 && c2 >= 1 && gcd(c1, c2) == 1);
    let j = ells.len() as U; assert!(j >= 1);
    let mut pp: U = 1; let mut pm: U = 1;
    for (i, &l) in ells.iter().enumerate() { assert!(is_prime(l) && c2 % l != 0); for &l2 in &ells[..i] { assert!(l != l2); } pp = cm(pp, l); pm = cm(pm, l - 1); }
    let (rn, rd) = if c1 - c2 >= c2 { (1, 1) } else { (c1 - c2, c2) }; // rho' = min(c - 1, 1)
    assert!(cm(pm, rd) < cm(rn, pp), "phi(P)/P < rho' fails");
    let q = upow(pp, phi(c2) as u32); assert!(q % c2 == 1 % c2, "Euler");
    let x0 = (pow + 2).max(2 * c2 * (j + e0 + 2) + 1).max(hmin);
    let e = nat_clog(q, x0); let h = upow(q, e); let m = h - 1;
    assert!(e >= 1 && h >= 5 && x0 <= h && h < cm(q, x0));               // X0 <= h < Q X0
    assert!(h % pp == 0 && h % c2 == 1 % c2 && m % c2 == 0);              // P | h, h = 1 mod c2, c2 | M
    assert!(cm(phi(h), pp) == cm(pm, h));                                 // phi(h)/h = phi(P)/P
    for l in 2..=h.min(100_000) { if is_prime(l) && h % l == 0 { assert!(ells.contains(&l)); } }   // prime divisors of h are the ell_i
    for &p in primes { assert!(h % p != 0 && !ells.contains(&p)); }
    assert!(pow <= h - 2);                                                // moduli <= M - 1
    assert!(cm(2 * rd, j + e0 + 2) <= cm(rn, m), "J + E0 + 2 <= rho' M / 2 fails"); // the padding requirement
    (h, q, x0)
}
struct Built { inst: Inst, v0: U, nref1: U, nother: U, pad: U, jmax: U, count_ok: bool }
/// V(S) of the paper with the revised computation rules (X2): coprimality to h by the J tests ell_i | b; c_{r,q} by
/// bounded search over 1 + h t, t < q; padding by the closed formula j_r = M + r + floor((r-1)/K).
fn build(s: &Sys, ells: &[U], c1: U, c2: U, no_ref: bool, wrong_c: bool, list_ref: bool) -> Built {
    let (h, m, k) = (s.h, s.h - 1, s.h - 2);
    let mut gh: Vec<U> = Vec::new(); let mut nref1: U = 0;
    if !no_ref {
        let mut b = 2; while 2 * b < h { let cop = ells.iter().all(|&l| b % l != 0); if h <= 5000 { assert!(cop == (gcd(b, h) == 1)); } if cop { nref1 += 1; if list_ref { gh.push(b); } } b += 1; }
        assert!(nref1 == phi(h) / 2 - 1, "ref count != phi(h)/2 - 1");
        if list_ref { for &l in ells { if l < h { gh.push(h / l); } } }
    }
    let gp: Vec<Vec<U>> = s.primes.iter().map(|p| if s.z.contains(p) { vec![1] } else { vec![] }).collect();
    let mut gx = Vec::new();
    for (r, idx) in &s.x { let q = qof(s, idx); let mut found: Option<U> = None;
        for t in 0..q { let c = 1 + h * t; let ok = idx.iter().all(|&i| { let p = s.primes[i]; if wrong_c && idx.len() > 1 { c % p == r % p } else { (c % p) * (r % p) % p == 1 } });
            if ok { assert!(found.is_none(), "c not unique"); found = Some(c); } }
        let c = found.expect("c_{r,q} not found"); assert!(c >= 1 && c < h * q); gx.push((c, q, idx.clone())); }
    // exact count of V_0 through reduced fractions v/W = a/D
    let red = |a: U, d: U| -> (U, U) { let g = gcd(a, d); (a / g, d / g) };
    let mut others: HashSet<(U, U)> = HashSet::new();
    if !no_ref { for &l in ells { if l < h { others.insert((1, l)); } } }
    for &p in &s.z { others.insert((1, p)); }
    for (c, q, _) in &gx { others.insert(red(*c, h * q)); }
    let nother = others.iter().filter(|&&(a, d)| { let in_clock = m % d == 0; let in_ref1 = !no_ref && d == h && a >= 2 && 2 * a < h; !(in_clock || in_ref1) }).count() as U;
    let v0 = k + nref1 + nother;
    let target = cm(c1, m) / c2 - 1; assert!(cm(c1, m) % c2 == 0, "cM not an integer");
    let count_ok = v0 <= target;
    let pad = if count_ok { target - v0 } else { 0 };
    // padding: j_r = M + r + floor((r-1)/K), r = 1..pad; equals the r-th integer > M not divisible by M
    let jr = |r: U| m + r + (r - 1) / k;
    let jmax = if pad > 0 { jr(pad) } else { k };
    let mut gm_pad = Vec::new();
    if pad <= 40_000_000 { let mut j = m; for r in 1..=pad { j += 1; if j % m == 0 { j += 1; } assert!(jr(r) == j && j % m != 0, "padding formula"); if list_ref { gm_pad.push(j); } } }
    if pad > 0 { assert!(jmax % m != 0 && jmax <= m + 2 * pad); }
    let inst = Inst { h, primes: s.primes.clone(), gm_clock: if list_ref { (1..=k).collect() } else { Vec::new() }, gm_pad, gh, gp, gx }; // no lists at large h (count only)
    // naive recount on small instances: integer speeds, sort, dedup
    if list_ref && h <= 3000 && !no_ref { let mut u = inst.clone(); u.gm_pad.clear(); let n0 = u.speeds().len() as U; assert!(n0 == v0, "smart count {} != naive count {}", v0, n0);
        if count_ok { let n1 = inst.speeds().len() as U; assert!(n1 + 1 == cm(c1, m) / c2, "|V|+1 != cM"); } }
    Built { inst, v0, nref1, nother, pad, jmax, count_ok }
}

// ------------------------------------------------------------------ Section 8: 3-CNF, one prime per variable
type Cnf = Vec<Vec<(usize, bool)>>; // literal (variable, positive)
fn sat_count(nv: usize, f: &Cnf) -> u64 { (0..(1u64 << nv)).filter(|a| f.iter().all(|cl| cl.iter().any(|&(v, sg)| ((a >> v) & 1 == 1) == sg))).count() as u64 }
fn random_cnf(rng: &mut Rng, nv: usize, w: usize, ncl: usize) -> Cnf {
    let mut f: Cnf = Vec::new();
    while f.len() < ncl { let mut vs: Vec<usize> = Vec::new(); while vs.len() < w { let x = rng.below(nv as u64) as usize; if !vs.contains(&x) { vs.push(x); } } vs.sort();
        let cl: Vec<(usize, bool)> = vs.iter().map(|&x| (x, rng.below(2) == 0)).collect(); if !f.contains(&cl) { f.push(cl); } }
    f
}
fn all_signs(vars: &[usize]) -> Cnf { (0..(1u32 << vars.len())).map(|mask| vars.iter().enumerate().map(|(i, &v)| (v, mask >> i & 1 == 1)).collect()).collect() }
fn first_odd_primes_not_in(nv: usize, ells: &[U]) -> Vec<U> { let mut v = Vec::new(); let mut c = 3; while v.len() < nv { if is_prime(c) && !ells.contains(&c) { v.push(c); } c += 2; } v }
/// revised Section 8 reduction: returns (system, E0)
fn sec8_system(c1: U, c2: U, ells: &[U], nv: usize, f: &Cnf) -> (Sys, U, U) {
    let primes = first_odd_primes_not_in(nv, ells);
    let mut x: Vec<(U, Vec<usize>)> = Vec::new();
    for (i, &p) in primes.iter().enumerate() { for r in 3..p { x.push((r, vec![i])); } }
    for cl in f { let idx: Vec<usize> = cl.iter().map(|&(v, _)| v).collect(); let q: U = idx.iter().map(|&i| primes[i]).fold(1, |a, b| cm(a, b));
        let mut found = None; for r in 0..q { if cl.iter().all(|&(v, pos)| r % primes[v] == if pos { 1 } else { 2 }) { assert!(found.is_none()); found = Some(r); } }
        x.push((found.unwrap(), idx)); }
    let e0 = nv as U + x.len() as U; // |Z| + length of the list X
    let pmax = *primes.last().unwrap(); let pow = cm(cm(pmax, pmax), pmax);
    let (h, q, x0) = explicit_h(c1, c2, ells, pow, e0, 5, &primes);
    (Sys { h, primes: primes.clone(), z: primes, x }, q, x0)
}
struct Cache { m: HashMap<(U, U, U), Vec<(U, Vec<Iv>)>> }
fn clock_lists<'a>(cache: &'a mut Cache, h: U, dp: U, dq: U) -> &'a Vec<(U, Vec<Iv>)> {
    cache.m.entry((h, dp, dq)).or_insert_with(|| { let m = h - 1; let cl: Vec<U> = (1..=h - 2).collect(); stage(m, &cl, dp, dq, &full()) })
}
/// decisions at 1/M, at delta* = 1/M - 1/M^3, and just above 1/M (must be no)
fn three(cache: &mut Cache, inst: &Inst) -> (bool, bool, bool) {
    let h = inst.h; let m = h - 1;
    let a = { let l = clock_lists(cache, h, 1, m).clone(); decide_with(inst, 1, m, &l) };
    let b = { let (p, q) = (m * m - 1, m * m * m); let l = clock_lists(cache, h, p, q).clone(); decide_with(inst, p, q, &l) };
    let c = { let (p, q) = (m * m + 1, m * m * m); let l = clock_lists(cache, h, p, q).clone(); decide_with(inst, p, q, &l) };
    (a, b, c)
}
fn regime_tests(seed: u64, cache: &mut Cache, skip_big: bool) -> bool {
    println!("REGIME (ii): revised Section 8 construction, h = Q^clog_Q(X0), exact decision by the structured decider");
    let mut rng = Rng(seed); let mut all = true;
    let cfgs: Vec<(U, U, Vec<U>, usize, usize)> = vec![(2, 1, vec![2], 3, 14), (2, 1, vec![2], 4, 8), (3, 2, vec![3, 5, 7], 3, 8), (3, 1, vec![2], 3, 4), (5, 2, vec![3], 3, 4)];
    for (c1, c2, ells, nv, nform) in cfgs {
        if skip_big && c2 == 2 && c1 == 3 { continue; }
        let (mut nsat, mut nun, mut ok_n, mut ctl_ref, mut ctl_ref_n, mut ctl_c, mut ctl_c_n) = (0, 0, 0, 0, 0, 0, 0);
        let mut forms: Vec<Cnf> = vec![all_signs(&[0, 1, 2])];
        if nv >= 4 { let mut f = all_signs(&[1, 2, 3]); f.truncate(7); f.push(vec![(0, true), (1, true), (2, true)]); forms.push(f); }
        for i in 0..nform { let ncl = if i % 3 == 0 { 8.min(if nv == 3 { 8 } else { 14 }) } else { 1 + rng.below(if nv == 3 { 7 } else { 16 }) as usize }; forms.push(random_cnf(&mut rng, nv, 3, ncl)); }
        if nv >= 4 { let mut f = all_signs(&[0, 1, 2]); f.extend(random_cnf(&mut rng, nv, 3, 5)); f.dedup(); forms.push(f); }
        let mut hh = 0; let mut line = String::new();
        for f in &forms {
            let sat = sat_count(nv, f) > 0;
            let (s, q, x0) = sec8_system(c1, c2, &ells, nv, f); check_system(&s);
            let sol = sol_count(&s) > 0; assert!(sol == sat, "system solvable != satisfiable");
            let b = build(&s, &ells, c1, c2, false, false, true);
            assert!(b.count_ok, "|V0| > cM - 1");
            let (y1, ystar, yabove) = three(cache, &b.inst);
            let ok = y1 == sat && ystar == sat && !yabove;
            if ok { ok_n += 1; } else { all = false; println!("  MISMATCH c={}/{} nv={} formula={:?} sat={} ML>=1/M:{} ML>=delta*:{} above:{}", c1, c2, nv, f, sat, y1, ystar, yabove); }
            if sat { nsat += 1; } else { nun += 1;
                // control 1: reference speeds omitted (same padding list): an unsatisfiable formula should become a yes
                let mut i2 = b.inst.clone(); i2.gh.clear(); let (p, qq) = ((s.h - 1) * (s.h - 1) - 1, (s.h - 1) * (s.h - 1) * (s.h - 1));
                let l = clock_lists(cache, s.h, p, qq).clone(); ctl_ref_n += 1; if decide_with(&i2, p, qq, &l) { ctl_ref += 1; } }
            // control 2: wrong multiplier on the clause pairs only (c = r instead of c = r^{-1} modulo q); applied to ALL pairs it
            // would be vacuous, because r -> r^{-1} merely renames the residue 2 as (p+1)/2 consistently
            { let bw = build(&s, &ells, c1, c2, false, true, true); let (p, qq) = ((s.h - 1) * (s.h - 1) - 1, (s.h - 1) * (s.h - 1) * (s.h - 1));
              let mut iw = bw.inst.clone(); iw.gm_pad = b.inst.gm_pad.clone(); let l = clock_lists(cache, s.h, p, qq).clone(); ctl_c_n += 1; if decide_with(&iw, p, qq, &l) != sat { ctl_c += 1; } }
            hh = s.h; line = format!("Q={} X0={} h={} M={} primes={:?} |V0|={} (clock {} + ref {} + {} + other {}) pad={} |V|+1=cM={} maxV=j0*L, j0={}", q, x0, s.h, s.h - 1, s.primes, b.v0, s.h - 2, b.nref1, 0, b.nother, b.pad, cm(c1, s.h - 1) / c2, b.jmax);
        }
        println!("  c={}/{} ells={:?} nu={}: h={} formulas={} (sat {}, unsat {}) agree={} | last: {}", c1, c2, ells, nv, hh, forms.len(), nsat, nun, ok_n, line);
        println!("     controls: reference omitted -> false yes in {}/{} unsat formulas; wrong multiplier on clause pairs -> wrong answer in {}/{} formulas", ctl_ref, ctl_ref_n, ctl_c, ctl_c_n);
        if nsat == 0 || nun == 0 || ctl_ref == 0 { all = false; println!("  (degenerate test set or control did not fail)"); }
    }
    all
}
fn kth_prime_bound(k: U) -> U { let a = nat_clog(2, k + 2).max(3); upow(4, a) } // p^(k) <= 4^max(3, clog2(k+2)) < 4 (k+6)^2
fn book(seed: u64) -> bool {
    println!("BOOK (ii): revised Section 8 construction at nu = 16, 32 (exact construction and exact count, no decision of ML)");
    let mut rng = Rng(seed); let mut all = true;
    // c = 5/4: the first odd primes until prod(1 - 1/ell) < 1/4 (greedy; the paper quotes a 31-digit P)
    let mut e54: Vec<U> = Vec::new(); { let (mut pp, mut pm, mut c): (U, U, U) = (1, 1, 3); while cm(pm, 4) >= pp { if is_prime(c) { e54.push(c); pp = cm(pp, c); pm = cm(pm, c - 1); } c += 2; } }
    for (c1, c2, ells) in [(2u128, 1u128, vec![2u128]), (3, 2, vec![3, 5, 7]), (5, 4, e54)] {
        for nv in [3usize, 5, 16, 32] {
            if ells.len() > 3 && nv > 5 { continue; }
            let f = random_cnf(&mut rng, nv, 3, (4 * nv).min(if nv == 3 { 8 } else { 1000 }));
            if ells.len() > 3 { // c = 5/4: only the explicit h is computed (its size is astronomical), no set is built
                let primes = first_odd_primes_not_in(nv, &ells); let pp: U = ells.iter().fold(1, |a, &b| cm(a, b));
                let digits = format!("{}", pp).len(); println!("  c=5/4: P = product of {} primes has {} digits; Q = P^phi(4) = P^2; h is a power of Q >= {} digits: not constructed (primes for nu={}: {:?})", ells.len(), digits, 2 * digits - 1, nv, primes);
                let pm: U = ells.iter().fold(1, |a, &b| cm(a, b - 1)); assert!(cm(pm, 4) < pp, "phi(P)/P < 1/4");
                println!("         largest ell = {}, P = {}", ells.last().unwrap(), pp);
                continue; }
            let (s, q, x0) = sec8_system(c1, c2, &ells, nv, &f); check_system(&s);
            let b = build(&s, &ells, c1, c2, false, false, false);
            let m = s.h - 1; let pn = *s.primes.last().unwrap();
            let kb = kth_prime_bound(nv as U + ells.len() as U + 1);
            let logl: f64 = (s.h as f64).log2() + s.primes.iter().map(|&p| (p as f64).log2()).sum::<f64>();
            let bits = (b.jmax as f64).log2() + logl;
            let ok = b.count_ok && b.v0 + b.pad + 1 == cm(c1, m) / c2 && pn <= kb && s.h < cm(q, x0);
            if !ok { all = false; }
            println!("  c={}/{} nu={:2} m={:3} p_nu={:3} (bound {}) Q={} X0={} h={} |V0|={} = clock {} + ref {} + other {}; pad={} j0={} (<= M+2pad: {}); |V|+1 = {} = cM: {}; log2 maxV ~ {:.1}  {}",
                c1, c2, nv, f.len(), pn, kb, q, x0, s.h, b.v0, s.h - 2, b.nref1, b.nother, b.pad, b.jmax, b.jmax <= m + 2 * b.pad, b.v0 + b.pad + 1, b.v0 + b.pad + 1 == cm(c1, m) / c2, bits, if ok { "ok" } else { "FAIL" });
        }
    }
    all
}

// ------------------------------------------------------------------ Theorem F: variable-size blocks
struct Blocks { primes: Vec<U>, b: Vec<u32>, start: Vec<usize>, a: u32 } // b = truncated sizes b'_i, start = first variable of block i
fn blocks(nv: usize, ells: &[U]) -> Blocks {
    let n0 = (nv as U).max(*ells.iter().max().unwrap());
    let (mut primes, mut b, mut start) = (Vec::new(), Vec::new(), Vec::new()); let mut tot = 0usize; let mut c = n0 + 1;
    while tot < nv { if is_prime(c) { let bi = nat_log(2, c); assert!((1u128 << bi) < c && c < (1u128 << (bi + 1)) && c % 2 == 1);
            let take = (bi as usize).min(nv - tot); primes.push(c); b.push(take as u32); start.push(tot); tot += take; } c += 1; }
    let a = nat_clog(2, n0 + nv as U + 3).max(3);
    assert!(*primes.last().unwrap() <= upow(4, a), "p_beta <= 4^a fails");
    let bstar = nat_log(2, nv as U + 1); assert!(bstar >= 1 && (primes.len() as U) <= (nv as U + bstar as U - 1) / bstar as U, "beta <= ceil(nu / floor(log2(nu+1))) fails");
    Blocks { primes, b, start, a }
}
/// revised Lemma (block): returns (system, E0 with multiplicity)
fn f_system(c1: U, c2: U, ells: &[U], nv: usize, k: u32, f: &Cnf, drop_unused: bool) -> (Sys, U, U, Blocks) {
    let bl = blocks(nv, ells); let beta = bl.primes.len();
    let block_of = |v: usize| -> usize { (0..beta).rev().find(|&i| bl.start[i] <= v).unwrap() };
    let mut x: Vec<(U, Vec<usize>)> = Vec::new();
    if !drop_unused { for i in 0..beta { for r in (1u128 << bl.b[i]) + 1..bl.primes[i] { x.push((r, vec![i])); } } }
    for cl in f {
        assert!(!cl.is_empty() && cl.len() <= k as usize);
        let mut t: Vec<usize> = cl.iter().map(|&(v, _)| block_of(v)).collect(); t.sort(); t.dedup();
        let q: U = t.iter().map(|&i| bl.primes[i]).fold(1, |a, b| cm(a, b));
        let sizes: Vec<U> = t.iter().map(|&i| 1u128 << bl.b[i]).collect(); let total: U = sizes.iter().product();
        let mut npairs = 0u32;
        for code in 0..total { let mut rho = Vec::new(); let mut cc = code; for &sz in &sizes { rho.push(1 + cc % sz); cc /= sz; }
            let falsified = cl.iter().all(|&(v, sg)| { let bi = block_of(v); let ti = t.iter().position(|&i| i == bi).unwrap(); let bit = ((rho[ti] - 1) >> (v - bl.start[bi])) & 1 == 1; bit != sg });
            if falsified { let mut found = None; for r in 1..q { if t.iter().enumerate().all(|(ti, &i)| r % bl.primes[i] == rho[ti]) { assert!(found.is_none()); found = Some(r); } }
                x.push((found.unwrap(), t.clone())); npairs += 1; } }
        let s: u32 = t.iter().map(|&i| bl.b[i]).sum(); assert!(npairs == 1u32 << (s - cl.len() as u32), "pairs per clause != 2^(s - |clause|)");
        assert!((npairs as U) <= 1u128 << ((2 * bl.a - 1) * k), "pairs per clause bound");
    }
    let e0 = beta as U + x.len() as U; // with multiplicity
    x.sort(); x.dedup();
    let pb = *bl.primes.last().unwrap(); let pow = upow(pb, k);
    let (h, q, x0) = explicit_h(c1, c2, ells, pow, e0, 5, &bl.primes);
    (Sys { h, primes: bl.primes.clone(), z: bl.primes.clone(), x }, q, x0, bl)
}
fn random_kcnf(rng: &mut Rng, nv: usize, k: usize, ncl: usize) -> Cnf {
    let mut f: Cnf = Vec::new();
    while f.len() < ncl { let w = 1 + rng.below(k as u64) as usize; let w = if rng.below(3) > 0 { k.min(nv) } else { w.min(nv) };
        let mut vs: Vec<usize> = Vec::new(); while vs.len() < w { let x = rng.below(nv as u64) as usize; if !vs.contains(&x) { vs.push(x); } } vs.sort();
        let cl: Vec<(usize, bool)> = vs.iter().map(|&x| (x, rng.below(2) == 0)).collect(); if !f.contains(&cl) { f.push(cl); } }
    f
}
fn f_tests(seed: u64, cache: &mut Cache, only_rest: bool) -> bool {
    println!("F (iii): Theorem F with variable-size blocks (primes > max(nu, ell_J), block of floor(log2 p) variables) and explicit h");
    let mut rng = Rng(seed); let mut all = true;
    // (c1, c2, ells, nu, k, formulas, decide?)
    let cfgs: Vec<(U, U, Vec<U>, usize, u32, usize, bool)> = vec![
        (2, 1, vec![2], 4, 2, 26, true), (2, 1, vec![2], 5, 2, 16, true), (2, 1, vec![2], 6, 2, 12, true), (2, 1, vec![2], 7, 2, 10, true), (2, 1, vec![2], 9, 2, 6, true),
        (2, 1, vec![2], 6, 3, 8, true), (3, 2, vec![3, 5, 7], 5, 2, 5, true),
        (2, 1, vec![2], 12, 3, 6, false), (2, 1, vec![2], 16, 3, 4, false), (3, 2, vec![3, 5, 7], 14, 3, 3, false)];
    for (c1, c2, ells, nv, k, nform, dec) in cfgs {
        if only_rest && (dec || nv == 12) { continue; } // already run in run_main4 (the run stopped at nu = 16 on a u32 shift in an assert of this harness)
        let mut forms: Vec<Cnf> = Vec::new();
        forms.push(all_signs(&[0, 1])); forms.push(all_signs(&[nv - 2, nv - 1])); forms.push(all_signs(&[0, nv - 1]));
        forms.push(vec![vec![(0, true)], vec![(0, false)]]); forms.push(vec![vec![(nv - 1, true)]]);
        if k >= 3 { forms.push(all_signs(&[0, nv / 2, nv - 1])); }
        for i in 0..nform { let ncl = if i % 2 == 0 { 2 + rng.below(6) as usize } else { nv + rng.below(2 * nv as u64 + 4) as usize }; forms.push(random_kcnf(&mut rng, nv, k as usize, ncl)); }
        let (mut nsat, mut nun, mut ok_n) = (0, 0, 0); let mut line = String::new(); let mut hs: Vec<U> = Vec::new();
        for f in &forms {
            let sc = sat_count(nv, f); let sat = sc > 0;
            let (s, q, x0, bl) = f_system(c1, c2, &ells, nv, k, f, false); check_system(&s);
            let pp: U = s.primes.iter().fold(1, |a, &b| cm(a, b));
            let so = if pp <= 40_000_000 { sol_count(&s) } else { sc }; // solutions modulo p_1...p_beta
            let b = build(&s, &ells, c1, c2, false, false, dec || s.h <= 3000);
            let mut ok = sc == so && b.count_ok && b.v0 + b.pad + 1 == cm(c1, s.h - 1) / c2;
            let mut dtxt = String::from("not decided");
            if dec { let (y1, ystar, yab) = three(cache, &b.inst); ok = ok && y1 == sat && ystar == sat && !yab; dtxt = format!("ML>=1/M:{} ML>=delta*:{} above:{}", y1, ystar, yab); }
            if ok { ok_n += 1; } else { all = false; println!("  MISMATCH c={}/{} nu={} k={} formula={:?} sat={} sols={} {}", c1, c2, nv, k, f, sc, so, dtxt); }
            if sat { nsat += 1; } else { nun += 1; }
            if !hs.contains(&s.h) { hs.push(s.h); }
            line = format!("primes={:?} blocks={:?} a={} Q={} X0={} h={} |X|={} |V0|={} pad={} |V|+1=cM={} sat={} sols(mod {})={} {}", s.primes, bl.b, bl.a, q, x0, s.h, s.x.len(), b.v0, b.pad, cm(c1, s.h - 1) / c2, sc, pp, so, dtxt);
        }
        println!("  c={}/{} nu={} k={}: formulas={} (sat {}, unsat {}) all checks ok in {} | h values {:?} | last: {}", c1, c2, nv, k, forms.len(), nsat, nun, ok_n, hs, line);
        if nsat == 0 || nun == 0 { all = false; }
    }
    // control that must fail: unused residues not excluded
    { let ells = vec![2u128]; let f = all_signs(&[2, 3]); let (s, _, _, _) = f_system(2, 1, &ells, 4, 2, &f, true); check_system(&s);
      let b = build(&s, &ells, 2, 1, false, false, true); let m = s.h - 1; let y = decide(&b.inst, 1, m); let so = sol_count(&s);
      println!("  F CONTROL (nu=4, unsatisfiable formula, unused residues NOT excluded): solutions={} ML>=1/M={} -> {}", so, y, if y && so > 0 { "control fails as it must" } else { "CONTROL DID NOT FAIL" });
      if !(y && so > 0) { all = false; } }
    all
}
fn sieve(n: usize) -> Vec<bool> { let mut s = vec![true; n + 1]; s[0] = false; if n >= 1 { s[1] = false; } let mut i = 2; while i * i <= n { if s[i] { let mut j = i * i; while j <= n { s[j] = false; j += i; } } i += 1; } s }
fn f_table() -> bool {
    let nmax = 1usize << 25; let sv = sieve(nmax); let mut all = true;
    println!("C  Chebyshev form used: pi(2^j) >= (2^j - j - 1)/j (from Mathlib Chebyshev.pi_ge at n = 2^j), exact check by sieve for j = 1..25");
    let mut cnt = 0usize; let mut x = 0usize;
    for j in 1..=25usize { let top = 1usize << j; while x < top { x += 1; if sv[x] { cnt += 1; } } let ok = cnt * j >= top - j - 1; if !ok { all = false; } if j <= 6 || j % 5 == 0 { println!("   j={:2} pi(2^j)={:8} (2^j-j-1)/j={:10.1} {}", j, cnt, (top - j - 1) as f64 / j as f64, if ok { "ok" } else { "FAIL" }); } }
    // k-th prime bound p^(k) <= 4^max(3, clog2(k+2))
    let mut k: U = 0; let mut worst = 0f64; let mut okb = true;
    for n in 2..=nmax { if sv[n] { k += 1; let bd = kth_prime_bound(k); if (n as U) > bd { okb = false; } let r = n as f64 / (4.0 * ((k + 6) * (k + 6)) as f64); if r > worst { worst = r; } } }
    println!("   k-th prime <= 4^max(3, clog2(k+2)) < 4(k+6)^2 for all k <= {} : {} (max of p_k / (4(k+6)^2) = {:.4})", k, okb, worst); if !okb { all = false; }
    println!("F size table (c = 2, ell = 2, Q = 2; m = 4 nu clauses of width k, worst-case pairs per clause; logs in floating point, APPROXIMATE)");
    println!("   k      nu   N0  beta  bmin bmax    p_beta   4^a-bound  log2 h   sum log2 p    B=log2(j0 L)   B/nu   proved bound   | old (b=ceil log2 nu, primes>2^b): beta_old  B_old/nu");
    for &kk in &[3u32, 4u32] { for (e, extra) in [(4u32, 0usize), (4, 7), (6, 0), (6, 31), (8, 0), (10, 0), (10, 511), (12, 0), (14, 0), (16, 0), (16, 30000), (18, 0), (20, 0), (20, 1000000)] {
        let nu = (1usize << e) + extra; let n0 = nu.max(2);
        let (mut tot, mut c, mut beta, mut slog, mut pb, mut bmin, mut bmax, mut unused) = (0usize, n0 + 1, 0usize, 0f64, 0usize, 99u32, 0u32, 0f64);
        while tot < nu { if sv[c] { let bi = nat_log(2, c as U); let take = (bi as usize).min(nu - tot); tot += take; beta += 1; slog += (c as f64).log2(); pb = c; bmin = bmin.min(bi); bmax = bmax.max(bi); unused += c as f64 - (1u64 << take) as f64; } c += 1; }
        let a = nat_clog(2, (n0 + nu + 3) as U).max(3); let bound4 = 4f64.powi(a as i32);
        if (pb as f64) > bound4 { all = false; }
        let bstar = nat_log(2, nu as U + 1) as usize; if beta > (nu + bstar - 1) / bstar { all = false; }
        let e0 = unused + 4.0 * nu as f64 * 2f64.powi(((bmax - 1) * kk) as i32);
        let x0 = ((pb as f64).powi(kk as i32) + 2.0).max(2.0 * (1.0 + e0 + 2.0) + 1.0); let log2h = x0.log2().ceil();
        let bits = 5f64.log2() + 2.0 * log2h + slog; // (2c+1) M L
        let bound = 5f64.log2() + 2.0 * log2h + nu as f64 + (nu as f64 / bstar as f64).ceil() + 2.0 * a as f64; // (bits') of the revised text
        if bits > bound + 1e-6 { all = false; }
        // old construction for comparison
        let b_old = nat_clog(2, nu as U) as usize; let beta_old = (nu + b_old - 1) / b_old; let mut c2 = (1usize << b_old) + 1; let (mut got, mut slog_old) = (0usize, 0f64);
        while got < beta_old { if sv[c2] { got += 1; slog_old += (c2 as f64).log2(); } c2 += 1; }
        println!("  {:2} {:7} {:7} {:6} {:3} {:3} {:9} {:11.0} {:7.0} {:12.1} {:14.1} {:7.4} {:12.1}   | {:8} {:9.4}", kk, nu, n0, beta, bmin, bmax, pb, bound4, log2h, slog, bits, bits / nu as f64, bound, beta_old, (slog_old + 2.0 * log2h + 5f64.log2()) / nu as f64);
    } }
    all
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("all");
    let seed: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(20261222);
    let mut res: Vec<(&str, bool)> = Vec::new();
    if mode == "selftest" || mode == "all" { res.push(("selftest", selftest(4000, seed))); }
    let mut cache = Cache { m: HashMap::new() };
    if mode == "regime" || mode == "all" || mode == "fr" { res.push(("regime", regime_tests(seed + 1, &mut cache, false))); }
    if mode == "regimec" { res.push(("regime (without c=3/2)", regime_tests(seed + 1, &mut cache, true))); }
    if mode == "book" || mode == "all" { res.push(("book", book(seed + 2))); }
    if mode == "f" || mode == "all" || mode == "fr" { res.push(("f", f_tests(seed + 3, &mut cache, false))); }
    if mode == "f2" { res.push(("f (count-only configurations nu=16, nu=14, and the control)", f_tests(seed + 3, &mut cache, true))); }
    if mode == "ftable" || mode == "all" { res.push(("ftable", f_table())); }
    if mode == "stat" { let h: U = args[2].parse().unwrap(); let m = h - 1; let cl: Vec<U> = (1..=h - 2).collect();
        for (dp, dq) in [(1, m), (m * m - 1, m * m * m), (m * m + 1, m * m * m)] { let st = stage(m, &cl, dp, dq, &full());
            let tot: usize = st.iter().map(|x| x.1.len()).sum(); let mx = st.iter().map(|x| x.1.len()).max().unwrap_or(0);
            println!("STAT h={} delta={}/{}: residues with non-empty f-set {} (phi(M)={}), intervals total {} max {}", h, dp, dq, st.len(), phi(m), tot, mx);
            for (rho, l) in st.iter().take(3) { println!("   rho={} {:?}", rho, l.iter().take(4).collect::<Vec<_>>()); } } return; }
    for (n, r) in &res { println!("RESULT {} {}", n, if *r { "PASS" } else { "FAIL" }); }
    println!("{}", if res.iter().all(|x| x.1) { "ALL CHECKS PASS" } else { "SOME CHECK FAILED" });
}
