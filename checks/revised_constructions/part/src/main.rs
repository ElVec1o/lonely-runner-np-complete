// part078 (arbitrary-precision decider): exact arbitrary-precision decider for LONELY on "block-structured" speed sets
//   V = B(L,k0) u B(c_1,k_1) u ... u B(c_m,k_m) u B(u,ku),  B(c,k) = { c*j*g^i : 1<=j<=K, 0<=i<=k },
//   L = prod m_i (pairwise coprime, coprime to M), c_i = M*L/m_i, u = L + sum beta_i c_i.
// What the decider uses (and nothing else):
//   (1) V is the union of the blocks above (true by construction: the speed list is generated from them);
//   (2) for a block, {t : ||t v|| >= delta for v in B(c,k)} = { t : t*c mod 1 in Y }, where
//       Y = { y in [0,1] : ||y j g^i|| >= delta } is COMPUTED by exact interval refinement (no lemma);
//   (3) with s = t*M*L:  t*L = s/M,  t*c_i = s/m_i,  t*u = s*u/(M*L)  (identities), and the Chinese remainder
//       theorem for the integer part of s (pairwise coprimality is asserted by gcd).
// It does NOT use the Block lemma, the Chain lemma, (F1)-(F4)/(G0)-(G5), or the completeness/soundness proofs.
// All arithmetic: num-bigint integers, exact rationals by cross-multiplication. No floating point in any decision.
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, ToPrimitive, Zero};
use std::env;

type Z = BigInt;
fn z(x: i64) -> Z { Z::from(x) }
fn zpow(b: &Z, e: u32) -> Z { let mut r = Z::one(); for _ in 0..e { r *= b; } r }
fn lcm_upto(k: u32) -> Z { let mut l = Z::one(); for j in 1..=k { l = l.lcm(&z(j as i64)); } l }

#[derive(Clone, Debug, PartialEq)]
struct YSet { d: Z, iv: Vec<(Z, Z)> } // intervals [lo,hi]/d inside [0,1]; open if strict

/// Exact set { y in [0,1] : ||y * j * g^i|| >= delta (or > delta), 1<=j<=K, 0<=i<=depth }, delta = dp/dq (need not be reduced)
fn yset(kk: u32, g: &Z, depth: u32, dp: &Z, dq: &Z, strict: bool) -> YSet { yset_cap(kk, g, depth, dp, dq, strict, 200_000).expect("yset cap") }
fn yset_cap(kk: u32, g: &Z, depth: u32, dp: &Z, dq: &Z, strict: bool, cap: usize) -> Option<YSet> {
    let l = lcm_upto(kk);
    let d = dq * &l * zpow(g, depth);
    let mut iv: Vec<(Z, Z)> = vec![(Z::zero(), d.clone())];
    let mut gi = Z::one();
    for i in 0..=depth {
        if i > 0 { gi *= g; }
        for j in 1..=kk {
            let v = z(j as i64) * &gi;
            let (p, rem) = d.div_rem(&v); assert!(rem.is_zero());
            let (a, rem2) = (dp * &p).div_rem(dq); assert!(rem2.is_zero());
            let b = &p - &a;
            let mut nv = Vec::new();
            for (lo, hi) in iv.iter() {
                let s0 = (lo - &b).div_ceil(&p);
                let s1 = (hi - &a).div_floor(&p);
                let mut s = s0;
                while s <= s1 {
                    let nl = std::cmp::max(lo.clone(), &s * &p + &a);
                    let nh = std::cmp::min(hi.clone(), &s * &p + &b);
                    if nl < nh || (!strict && nl == nh) { nv.push((nl, nh)); }
                    s += 1;
                    if nv.len() > cap { return None; }
                }
            }
            iv = nv;
        }
    }
    Some(YSet { d, iv })
}

fn merge(mut iv: Vec<(Z, Z)>) -> Vec<(Z, Z)> {
    iv.sort();
    let mut out: Vec<(Z, Z)> = Vec::new();
    for (lo, hi) in iv { if let Some(last) = out.last_mut() { if lo <= last.1 { if hi > last.1 { last.1 = hi; } continue; } } out.push((lo, hi)); }
    out
}

#[derive(Clone)]
struct Inst { kk: u32, mm: Z, g: Z, mods: Vec<Z>, betas: Vec<Z>, kbits: Vec<u32>, k0: u32, ku: u32, use_sum: bool }

impl Inst {
    /// (number of speeds before merging coincidences, bit length of the largest speed)
    fn size(&self) -> (usize, u64) {
        let l = self.l(); let kz = z(self.kk as i64);
        let mut n = self.kk as usize * (self.k0 as usize + 1); let mut mx = &l * &kz * zpow(&self.g, self.k0);
        for (m, k) in self.mods.iter().zip(self.kbits.iter()) { n += self.kk as usize * (*k as usize + 1); let x = &self.mm * &l / m * &kz * zpow(&self.g, *k); if x > mx { mx = x; } }
        if self.use_sum { n += self.kk as usize * (self.ku as usize + 1); let x = self.u() * &kz * zpow(&self.g, self.ku); if x > mx { mx = x; } }
        (n, mx.bits())
    }
    fn l(&self) -> Z { self.mods.iter().fold(Z::one(), |a, b| a * b) }
    fn u(&self) -> Z { let l = self.l(); let mut u = l.clone(); for (m, b) in self.mods.iter().zip(self.betas.iter()) { u += b * (&self.mm * &l / m); } u }
    fn speeds(&self) -> Vec<Z> {
        let l = self.l(); let mut v = Vec::new();
        let mut blk = |c: &Z, k: u32| { for i in 0..=k { for j in 1..=self.kk { v.push(c * z(j as i64) * zpow(&self.g, i)); } } };
        blk(&l, self.k0);
        for (m, k) in self.mods.iter().zip(self.kbits.iter()) { blk(&(&self.mm * &l / m), *k); }
        if self.use_sum { blk(&self.u(), self.ku); }
        v.sort(); v.dedup(); v
    }
}

thread_local! { static WIT: std::cell::RefCell<Option<(Z, Z)>> = std::cell::RefCell::new(None); }

/// direct certificate check, independent of the decider: ||t v|| >= delta for every speed, t = tn/td
fn verify_witness(inst: &Inst, tn: &Z, td: &Z, dp: &Z, dq: &Z) -> bool {
    for v in inst.speeds() { let r = (tn * &v).mod_floor(td); if !(dp * td <= dq * &r && dq * &r <= (dq - dp) * td) { return false; } }
    true
}

struct Opt { r: Z, fl: Z, fh: Z, d: Z }

fn options(mu: &Z, y: &YSet, strict: bool) -> Vec<Opt> {
    let mut o = Vec::new();
    for (lo, hi) in y.iv.iter() {
        let xl = mu * lo; let xh = mu * hi;
        let mut r = xl.div_floor(&y.d); let r1 = xh.div_floor(&y.d);
        while r <= r1 {
            let fl = std::cmp::max(&xl - &r * &y.d, Z::zero());
            let fh = std::cmp::min(&xh - &r * &y.d, y.d.clone());
            if fl < fh || (!strict && fl == fh) { o.push(Opt { r: r.mod_floor(mu), fl, fh, d: y.d.clone() }); }
            r += 1;
            if o.len() > 2_000_000 { panic!("options cap"); }
        }
    }
    o
}

struct Ctx<'a> { lists: Vec<(Z, Vec<Opt>, Z)>, strict: bool, use_sum: bool, u: Z, ml: Z, yu: &'a YSet, leaves: u64, nodes: u64 }

fn dfs(c: &mut Ctx, lev: usize, n: &Z, pi: &Z, fl: &(Z, Z), fh: &(Z, Z)) -> bool {
    c.nodes += 1;
    if lev == c.lists.len() {
        c.leaves += 1;
        if !c.use_sum { if !c.strict { WIT.with(|w| *w.borrow_mut() = Some((n * &fl.1 + &fl.0, &fl.1 * &c.ml))); } return true; }
        // z = (n + f) * u / ml, f in [fl, fh]; need z mod 1 in Yu
        let zlo_n = (n * &fl.1 + &fl.0) * &c.u; let zlo_d = &fl.1 * &c.ml;
        let zhi_n = (n * &fh.1 + &fh.0) * &c.u; let zhi_d = &fh.1 * &c.ml;
        for (a, b) in c.yu.iv.iter() {
            let x_n = &zlo_n * &c.yu.d - b * &zlo_d; let x_d = &zlo_d * &c.yu.d; // zlo - b/Du
            let y_n = &zhi_n * &c.yu.d - a * &zhi_d; let y_d = &zhi_d * &c.yu.d; // zhi - a/Du
            let ok = if c.strict { x_n.div_floor(&x_d) + 1 <= y_n.div_ceil(&y_d) - 1 } else { x_n.div_ceil(&x_d) <= y_n.div_floor(&y_d) };
            if ok {
                if !c.strict {
                    // witness: z* = max(zlo, a/Du + n), n = ceil(zlo - b/Du); t* = z*/u
                    let nn = x_n.div_ceil(&x_d);
                    let (c_n, c_d) = (a + &nn * &c.yu.d, c.yu.d.clone());
                    let (zn, zd) = if &c_n * &zlo_d > &zlo_n * &c_d { (c_n, c_d) } else { (zlo_n.clone(), zlo_d.clone()) };
                    WIT.with(|w| *w.borrow_mut() = Some((zn, &zd * &c.u)));
                }
                return true;
            }
        }
        return false;
    }
    let nopt = c.lists[lev].1.len();
    for oi in 0..nopt {
        let (nn, npi, nfl, nfh);
        {
            let (mu, opts, inv) = &c.lists[lev]; let o = &opts[oi];
            // intersect f-intervals
            let l2 = (o.fl.clone(), o.d.clone()); let h2 = (o.fh.clone(), o.d.clone());
            nfl = if &l2.0 * &fl.1 > &fl.0 * &l2.1 { l2 } else { fl.clone() };
            nfh = if &h2.0 * &fh.1 < &fh.0 * &h2.1 { h2 } else { fh.clone() };
            let lhs = &nfl.0 * &nfh.1; let rhs = &nfh.0 * &nfl.1;
            if lhs > rhs || (c.strict && lhs == rhs) { continue; }
            nn = n + pi * ((&o.r - n) * inv).mod_floor(mu);
            npi = pi * mu;
        }
        if dfs(c, lev + 1, &nn, &npi, &nfl, &nfh) { return true; }
        if c.nodes > 400_000_000 { panic!("node cap"); }
    }
    false
}

/// Structured exact decision: is there t with ||t v|| >= delta (strict: >) for all v in the instance?
fn decide(inst: &Inst, dp: &Z, dq: &Z, strict: bool) -> (bool, u64) { decide_cap(inst, dp, dq, strict, 200_000).expect("cap") }
fn decide_cap(inst: &Inst, dp: &Z, dq: &Z, strict: bool, cap: usize) -> Option<(bool, u64)> {
    let l = inst.l();
    // assert coprimality (CRT)
    let mut all = vec![inst.mm.clone()]; all.extend(inst.mods.iter().cloned());
    for i in 0..all.len() { for j in 0..i { assert!(all[i].gcd(&all[j]).is_one(), "moduli not coprime"); } }
    let mut cache: std::collections::BTreeMap<u32, YSet> = std::collections::BTreeMap::new();
    let mut depths = vec![inst.k0, inst.ku]; depths.extend(inst.kbits.iter().cloned());
    for k in depths { if !cache.contains_key(&k) { cache.insert(k, yset_cap(inst.kk, &inst.g, k, dp, dq, strict, cap)?); } }
    let y0 = cache[&inst.k0].clone();
    let yu = cache[&inst.ku].clone();
    let mut lists: Vec<(Z, Vec<Opt>, Z)> = Vec::new();
    let mut pi = Z::one();
    let mut push = |mu: &Z, y: &YSet, pi: &mut Z| {
        let e = pi.extended_gcd(mu); assert!(e.gcd.is_one());
        let inv = e.x.mod_floor(mu);
        lists.push((mu.clone(), options(mu, y, strict), inv)); *pi *= mu;
    };
    push(&inst.mm, &y0, &mut pi);
    for (m, k) in inst.mods.iter().zip(inst.kbits.iter()) { push(m, &cache[k], &mut pi); }
    let ml = &inst.mm * &l;
    let mut c = Ctx { lists, strict, use_sum: inst.use_sum, u: inst.u(), ml, yu: &yu, leaves: 0, nodes: 0 };
    let r = dfs(&mut c, 0, &Z::zero(), &Z::one(), &(Z::zero(), Z::one()), &(Z::one(), Z::one()));
    Some((r, c.nodes))
}

/// Generic brute force (independent): every left endpoint (s+delta)/v of every speed, tested on all speeds. u128 exact.
fn brute(speeds: &[u128], dp: u128, dq: u128, strict: bool) -> bool {
    for &v in speeds {
        let den = v * dq;
        for s in 0..v {
            let num = s * dq + dp;
            let mut ok = true;
            for &w in speeds {
                let x = (num % den) * (w % den) % den; // t*w mod 1 = x/den ; den <= ~1e9, product < 1e18*... fits u128
                let lo = dp * v; let hi = (dq - dp) * v;
                if x < lo || x > hi || (strict && x == hi) { ok = false; break; }
            }
            if ok { return true; }
        }
    }
    false
}

struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn below(&mut self, n: u64) -> u64 { (self.next() >> 11) % n } }

fn selftest(count: usize, seed: u64, maxv: u128, kmax: u64) {
    let mut rng = Rng(seed);
    let primes = [5i64, 7, 11, 13, 17, 19, 23, 29, 31];
    let (mut done, mut yes, mut mism, mut flipped, mut strictdiff) = (0, 0, 0, 0, 0);
    let mut shapes = std::collections::BTreeMap::new();
    while done < count {
        let kk = 1 + rng.below(kmax) as u32;
        let mm = if rng.below(4) == 0 { 2 + rng.below(5) as i64 } else { kk as i64 + 1 };
        let g = match rng.below(4) { 0 => 2, 1 => 3, _ => kk as i64 + 2 };
        let nm = 1 + rng.below(3) as usize;
        let mut mods: Vec<Z> = Vec::new();
        while mods.len() < nm { let p = primes[rng.below(9) as usize]; if mm % p != 0 && !mods.contains(&z(p)) { mods.push(z(p)); } }
        let betas: Vec<Z> = mods.iter().map(|m| z(rng.below(2 * m.to_u64().unwrap()) as i64)).collect();
        let kbits: Vec<u32> = mods.iter().map(|_| rng.below(3) as u32).collect();
        let inst = Inst { kk, mm: z(mm), g: z(g), mods, betas, kbits, k0: rng.below(4) as u32, ku: rng.below(3) as u32, use_sum: rng.below(8) != 0 };
        let sp = inst.speeds();
        if sp.last().unwrap() > &Z::from(maxv) { continue; }
        // threshold: random p/q, biased to the interesting range around 1/(K+1) - small
        let dq = 2 + rng.below(40) as i64; let dp = 1 + rng.below(((dq - 1) / 2).max(1) as u64) as i64;
        if 2 * dp > dq { continue; }
        let spu: Vec<u128> = sp.iter().map(|x| x.to_u128().unwrap()).collect();
        for strict in [false, true] {
            let (r, _) = decide(&inst, &z(dp), &z(dq), strict);
            if r && !strict { let (tn, td) = WIT.with(|w| w.borrow().clone()).unwrap(); if !verify_witness(&inst, &tn, &td, &z(dp), &z(dq)) { mism += 1; println!("WITNESS-FAIL"); } }
            let b = brute(&spu, dp as u128, dq as u128, strict);
            if r != b { mism += 1; println!("MISMATCH strict={} K={} M={} g={} mods={:?} betas={:?} kbits={:?} k0={} ku={} sum={} delta={}/{} structured={} brute={}", strict, inst.kk, inst.mm, inst.g, inst.mods, inst.betas, inst.kbits, inst.k0, inst.ku, inst.use_sum, dp, dq, r, b); }
            if r { yes += 1; }
            // control that must be able to fail: decide with the wrong strictness, compare with brute
            let (rw, _) = decide(&inst, &z(dp), &z(dq), !strict);
            if rw != b { flipped += 1; }
            if strict { let (rc, _) = decide(&inst, &z(dp), &z(dq), false); if rc != r { strictdiff += 1; } }
        }
        *shapes.entry((inst.kk, inst.mods.len(), inst.use_sum)).or_insert(0u32) += 1;
        done += 1;
    }
    println!("SELFTEST instances={} decisions={} yes={} mismatches={} wrong-strictness-control-disagreements={} closed!=strict={}", done, 2 * done, yes, mism, flipped, strictdiff);
    println!("shapes (K, #moduli, sum chain): {:?}", shapes);
}

fn units(mm: u32) -> Vec<u32> { (1..mm).filter(|a| a.gcd(&mm) == 1).collect() }
fn inv_mod(a: u32, mm: u32) -> u32 { (1..mm).find(|j| (a * j) % mm == 1).unwrap() }

/// predicted set of the Chain lemma (Lemma chain2 / block2 of the earlier text), over denominator d = M*q*lcm(1..K)*g^k
fn predicted(kk: u32, g: &Z, depth: u32, p: &Z, q: &Z, swap: bool, exc: bool) -> Vec<(Z, Z)> {
    let mm = kk + 1; let l = lcm_upto(kk);
    let d = z(mm as i64) * q * &l * zpow(g, depth);
    let mut iv = Vec::new();
    let w = |j: u32| -> Z { &d * p / (q * z(j as i64) * zpow(g, depth)) }; // eps/(j g^k) in units 1/d (exact)
    for a in units(mm) {
        let mut j1 = if mm == 2 { 1 } else { inv_mod(a, mm) }; let mut j2 = mm - j1;
        if swap { std::mem::swap(&mut j1, &mut j2); }
        let c = &d * z(a as i64) / z(mm as i64);
        iv.push((&c - w(j1), &c + w(j2)));
    }
    if exc && depth == 0 && q == &(p * z((mm * (mm + 1)) as i64)) {
        for b in units(mm + 1) { let x = &d * z(b as i64) / z(mm as i64 + 1); iv.push((x.clone(), x)); }
    }
    merge(iv)
}

fn chain(kmin: u32, kmax: u32, dmax: u32) {
    // eps = (fn/fd) / (M(M+1)), factors within the hypothesis (<= 1) and outside (exploratory)
    let facs: [(i64, i64); 7] = [(1, 1), (9, 10), (2, 3), (1, 2), (1, 7), (1, 100), (999, 1000)];
    let (mut cases, mut fails, mut ctl_swap, mut ctl_swap_n, mut ctl_g, mut ctl_g_n, mut ctl_e, mut ctl_e_n) = (0, 0, 0, 0, 0, 0, 0, 0);
    for kk in kmin..=kmax {
        let mm = kk + 1; let g = z(kk as i64 + 2);
        for (fnn, fd) in facs.iter() {
            let p0 = z(*fnn); let q0 = z(*fd) * z((mm * (mm + 1)) as i64); let gg = p0.gcd(&q0); let (p, q) = (&p0 / &gg, &q0 / &gg);
            let dp = &q - &p * z(mm as i64); let dq = z(mm as i64) * &q; // delta = 1/M - p/q (unreduced)
            for depth in 0..=dmax {
                let y = yset(kk, &g, depth, &dp, &dq, false);
                let got = merge(y.iv.clone());
                let pred = predicted(kk, &g, depth, &p, &q, false, true);
                cases += 1;
                if got != pred { fails += 1; println!("CHAIN-FAIL K={} eps={}/{} depth={} got {} intervals, predicted {}", kk, p, q, depth, got.len(), pred.len()); }
                if kk >= 2 { ctl_swap_n += 1; if got != predicted(kk, &g, depth, &p, &q, true, true) { ctl_swap += 1; } }
                if depth == 0 && *fnn == 1 && *fd == 1 && units(mm + 1).len() > 2 { ctl_e_n += 1; if got != predicted(kk, &g, depth, &p, &q, false, false) { ctl_e += 1; } }
                if depth >= 1 && *fnn == 1 && *fd == 1 {
                    // wrong multiplier g' = 2M+1 (also = 1 mod M): the lemma's formula with g' must fail
                    let g2 = z(2 * mm as i64 + 1);
                    let y2 = yset(kk, &g2, depth, &dp, &dq, false);
                    ctl_g_n += 1; if merge(y2.iv) != predicted(kk, &g2, depth, &p, &q, false, true) { ctl_g += 1; }
                }
            }
        }
        println!("chain K={} done: cumulative cases={} fails={}", kk, cases, fails);
    }
    println!("CHAIN K={}..{} depth 0..{} cases={} FAILS={} | controls: swapped j1/j2 differ {}/{}; exceptional points omitted differ {}/{}; g=2M+1 differ {}/{}", kmin, kmax, dmax, cases, fails, ctl_swap, ctl_swap_n, ctl_e, ctl_e_n, ctl_g, ctl_g_n);
    // exploratory: outside the hypothesis
    for (fnn, fd) in [(11i64, 10i64), (6, 5), (36, 25), (747, 500), (3, 2), (2, 1), (3, 1)] {
        let mut line = format!("EXPLORE eps={}/{} x 1/(M(M+1)): ", fnn, fd);
        for kk in kmin..=kmax.min(12) {
            let mm = kk + 1; let g = z(kk as i64 + 2);
            let p0 = z(fnn); let q0 = z(fd) * z((mm * (mm + 1)) as i64); let gg = p0.gcd(&q0); let (p, q) = (&p0 / &gg, &q0 / &gg);
            let dp = &q - &p * z(mm as i64); let dq = z(mm as i64) * &q;
            if dp <= Z::zero() { continue; }
            let mut s = String::new();
            for depth in 0..=3u32.min(dmax) { let y = yset(kk, &g, depth, &dp, &dq, false); s.push(if merge(y.iv) == predicted(kk, &g, depth, &p, &q, false, false) { 'Y' } else { 'n' }); }
            line += &format!("K{}:{} ", kk, s);
        }
        println!("{}  (one letter per depth 0..3; Y = formula still exact)", line);
    }
}

thread_local! { static CTL: std::cell::RefCell<(u64, u64, u64, u64)> = std::cell::RefCell::new((0, 0, 0, 0)); }
/// Nat.log b n: the largest k with b^k <= n (0 if n < b)
fn nat_log(b: &Z, n: &Z) -> u32 { let mut k = 0; let mut x = b.clone(); while &x <= n { k += 1; x *= b; } k }
/// Nat.clog b n: the least k with n <= b^k
fn nat_clog(b: &Z, n: &Z) -> u32 { let mut k = 0; let mut x = Z::one(); while &x < n { k += 1; x *= b; } k }
fn partition(a: &[i64]) -> bool { let s: i64 = a.iter().sum(); if s % 2 != 0 { return false; } let mut bits: u128 = 1; for &x in a { bits |= bits << x; } (bits >> (s / 2)) & 1 == 1 }
fn qz(n: &Z) -> Q { Q::from_integer(n.clone()) }
fn fact(n: u64) -> Z { let mut r = Z::one(); for i in 2..=n { r *= z(i as i64); } r }

/// paper Section 4 construction at the exact constants. Returns the instance and a hypothesis report.
fn build(kk: u32, p: &Z, q: &Z, a: &[i64], tvar: bool) -> (Inst, String, bool) {
    let m = a.len(); let mm = z(kk as i64 + 1); let g = z(kk as i64 + 2); let kz = z(kk as i64);
    let asum: i64 = a.iter().sum();
    let t = if tvar { q * z(asum + 1) } else { z(asum) + q };
    let kappa = z(2) * &kz * &g * &mm * fact(m as u64);
    let mods: Vec<Z> = (1..=m).map(|i| &t * &kappa * z(i as i64) + 1).collect();
    let betas: Vec<Z> = (1..=m).map(|i| z(a[i - 1]) * &kappa * z(i as i64)).collect();
    let eps = Q::new(p.clone(), q.clone());
    let eta = |k: u32| -> Q { &eps / qz(&zpow(&g, k)) };
    let mmax = mods.last().unwrap().clone();
    let kbits: Vec<u32> = mods.iter().map(|mi| { let mut k = 0; loop { let x = eta(k) * qz(&mm) * qz(mi); if x >= Q::one() && x < qz(&g) { break k; } assert!(x >= Q::one()); k += 1; } }).collect();
    let mut ku = 0; while eta(ku) > Q::new(Z::one(), z(2) * &mm * &t) { ku += 1; }
    let mut k0 = 0; while eta(k0) >= Q::new(Z::one(), p * &kz * &mm * &mm * &mm * &mmax) { k0 += 1; }
    // ---- closed-form depths by integer floor/ceiling logarithms; must coincide with the 'least k' values above
    let (kbits_l, ku_l, k0_l) = (kbits.clone(), ku, k0);
    let y_i: Vec<Z> = mods.iter().map(|mi| (p * &mm * mi).div_floor(q)).collect();           // Y_i = floor(p M m_i / q)
    let y_u = (z(2) * &mm * &t * p).div_ceil(q);                                              // Y_u = ceil(2 M T p / q)
    let y_0 = (p * p * &kz * &mm * &mm * &mm * &mmax).div_floor(q);                           // Y_0 = floor(p^2 K M^3 m_max / q)
    let kbits: Vec<u32> = y_i.iter().map(|y| nat_log(&g, y)).collect();
    let ku = nat_clog(&g, &y_u);
    let k0 = nat_clog(&g, &(&y_0 + 1));
    assert!(kbits == kbits_l && ku == ku_l && k0 == k0_l, "CLOSED-FORM DEPTH MISMATCH");
    // the inequalities (D1)-(D4) of the revised text, checked directly in integers
    for (mi, k) in mods.iter().zip(kbits.iter()) { let gk = zpow(&g, *k); assert!(q * &gk <= p * &mm * mi && p * &mm * mi < q * &gk * &g && *k >= 1, "D1"); }
    { let gk = zpow(&g, ku); assert!(z(2) * &mm * &t * p <= q * &gk && ku >= 1 && q * &gk < z(2) * &mm * &t * p * &g, "D2"); }
    { let gk = zpow(&g, k0); assert!(p * p * &kz * &mm * &mm * &mm * &mmax < q * &gk && k0 >= 1 && zpow(&g, k0 - 1) <= y_0, "D3"); }
    // controls: three wrong closed forms, counted when they differ from the true depth
    CTL.with(|c| { let mut c = c.borrow_mut(); c.0 += 1;
        if y_i.iter().zip(kbits.iter()).any(|(y, k)| nat_clog(&g, y) != *k) { c.1 += 1; }
        if nat_log(&g, &y_u) != ku { c.2 += 1; }
        if nat_clog(&g, &y_0) != k0 { c.3 += 1; } });
    // hypotheses (F2), (F3), depths >= 1
    let mut ok = true;
    for (mi, k) in mods.iter().zip(kbits.iter()) { if !(eta(*k) * qz(&mm) * qz(mi) + qz(&kz) * qz(&mm) * qz(&mm) * eta(k0) < qz(&g)) { ok = false; } if *k < 1 { ok = false; } }
    let mut e1 = Q::zero(); let mut sb = Q::zero();
    for i in 0..m { e1 += Q::new(z(a[i]), &mm * &t * &mods[i]); sb += Q::new(betas[i].clone(), mods[i].clone()); }
    let e0 = eta(k0) * (Q::one() + qz(&mm) * sb);
    let mt = Q::new(Z::one(), &mm * &t);
    if !(qz(&kz) * &e1 <= eta(ku)) || !(eta(ku) + &e1 + &e0 < mt) || ku < 1 || k0 < 1 { ok = false; }
    let inst = Inst { kk, mm, g, mods, betas, kbits, k0, ku, use_sum: true };
    let (nv, nb) = inst.size();
    let info = format!("T={} kappa={} m_i={:?} L={} u={} depths(bits i=1..m)={:?} k_u={} k_0={} |V|={} maxV_bits={} hyp(F2,F3,depths>=1)={}", t, kappa, inst.mods, inst.l(), inst.u(), inst.kbits, ku, k0, nv, nb, ok);
    (inst, info, ok)
}

/// Gap construction. kappa_test = None -> exact kappa = 2K(K+1)(K+2) S!
fn build_gap(kk: u32, p: &Z, q: &Z, p2: &Z, q2: &Z, kappa_test: Option<Z>, a: &[i64]) -> (Inst, String, bool) {
    let m = a.len(); let mm = z(kk as i64 + 1); let g = z(kk as i64 + 2); let kz = z(kk as i64);
    let asum: i64 = a.iter().sum();
    let eps = Q::new(p.clone(), q.clone()); let eps2 = Q::new(p2.clone(), q2.clone()); let lam = &eps2 / &eps;
    assert!(lam >= Q::one() && lam < qz(&g));
    let t = z(asum) + q;
    let r0 = qz(&z(2)) * &lam * qz(&z(m as i64)) / (qz(&g) - &lam);
    let s_big = (qz(&g) * &r0).ceil().to_integer() + z(m as i64);
    let exact = kappa_test.is_none();
    let kappa = match kappa_test { Some(k) => k, None => z(2) * &kz * &mm * &g * fact(s_big.to_u64().unwrap()) };
    let eta = |k: u32| -> Q { &eps / qz(&zpow(&g, k)) };
    let rr = |k: u32| -> Q { qz(&zpow(&g, k)) / (&eps * qz(&mm) * qz(&t) * qz(&kappa)) };
    let mut ks = 1; while rr(ks) < r0 { ks += 1; }
    let r = rr(ks); let s1 = r.ceil().to_integer();
    let svals: Vec<Z> = (0..m).map(|i| &s1 + z(i as i64)).collect();
    let mods: Vec<Z> = svals.iter().map(|s| &t * &kappa * s + 1).collect();
    let betas: Vec<Z> = (0..m).map(|i| z(a[i]) * &kappa * &svals[i]).collect();
    let mut ku = 0; while &lam * eta(ku) > Q::new(Z::one(), z(2) * &mm * &t) { ku += 1; }
    let bound = std::cmp::min(Q::new(Z::one(), z(6) * &mm * (&mm + 1) * &t), (qz(&g) - &lam) / qz(&(z(4) * &kz * &mm * &mm)));
    let mut k0 = 0; while &lam * eta(k0) >= bound { k0 += 1; }
    // ---- closed-form depths of the gap construction; must coincide with the 'least k' values above
    { let ystar = (&r0 * &eps * qz(&mm) * qz(&t) * qz(&kappa)).ceil().to_integer();      // Y_* = ceil(R_0 eps M T kappa)
      let yu = (qz(&z(2)) * qz(&mm) * qz(&t) * &eps2).ceil().to_integer();               // Y_u = ceil(2 M T eps')
      let y0 = (&eps2 / &bound).floor().to_integer();                                     // Y_0 = floor(eps' / min{...})
      let ks_c = std::cmp::max(1, nat_clog(&g, &ystar)); let ku_c = nat_clog(&g, &yu); let k0_c = nat_clog(&g, &(&y0 + 1));
      assert!(ks_c == ks && ku_c == ku && k0_c == k0, "GAP CLOSED-FORM DEPTH MISMATCH");
      CTL.with(|c| { c.borrow_mut().0 += 1; }); }
    // hypotheses: pairwise coprime, M | kappa, (G0) s_i<=S, (G2), (G3), (G5)
    let mut ok = true; let mut why = String::new();
    for i in 0..m { for j in 0..i { if !mods[i].gcd(&mods[j]).is_one() { ok = false; why += "coprime "; } } if !mods[i].gcd(&mm).is_one() { ok = false; why += "coprimeM "; } }
    if !(&kappa % &mm).is_zero() { ok = false; why += "M|kappa "; }
    if exact && svals.last().unwrap() > &s_big { ok = false; why += "G0 "; }
    for mi in mods.iter() {
        if !(eta(ks) * qz(&mm) * qz(mi) >= Q::one()) { ok = false; why += "G2a "; }
        if !(&lam * eta(ks) * qz(&mm) * qz(mi) + qz(&kz) * qz(&mm) * qz(&mm) * &lam * eta(k0) < qz(&g)) { ok = false; why += "G2b "; }
    }
    let mut e1 = Q::zero(); let mut sb = Q::zero();
    for i in 0..m { e1 += Q::new(z(a[i]), &mm * &t * &mods[i]); sb += Q::new(betas[i].clone(), mods[i].clone()); }
    let e0 = &lam * eta(k0) * (Q::one() + qz(&mm) * sb);
    if !(qz(&kz) * &e1 <= eta(ku)) { ok = false; why += "G3a "; }
    if !(&lam * eta(ku) + &e1 + &e0 < Q::new(Z::one(), &mm * &t)) { ok = false; why += "G3b "; }
    if ks < 1 || ku < 1 || k0 < 1 { ok = false; why += "G5 "; }
    let kbits = vec![ks; m];
    let inst = Inst { kk, mm, g, mods, betas, kbits, k0, ku, use_sum: true };
    let (nv, nb) = inst.size();
    let info = format!("lambda={} T={} S={} kappa_bits={} exact_kappa={} k*={} s_1_bits={} m_i_bits={} k_u={} k_0={} |V|={} maxV_bits={} hyp={} {}", lam, t, s_big, kappa.bits(), exact, ks, svals[0].bits(), inst.mods[0].bits(), ku, k0, nv, nb, ok, why);
    (inst, info, ok)
}

fn delta_of(kk: u32, p: &Z, q: &Z) -> (Z, Z) { let mm = z(kk as i64 + 1); let dn = q - p * &mm; let dd = &mm * q; let gg = dn.gcd(&dd); (&dn / &gg, &dd / &gg) }

fn multisets(m: usize, amax: i64) -> Vec<Vec<i64>> {
    fn rec(m: usize, lo: i64, amax: i64, cur: &mut Vec<i64>, out: &mut Vec<Vec<i64>>) { if cur.len() == m { out.push(cur.clone()); return; } for x in lo..=amax { cur.push(x); rec(m, x, amax, cur, out); cur.pop(); } }
    let mut out = Vec::new(); rec(m, 1, amax, &mut Vec::new(), &mut out); out
}

fn run_red(kk: u32, p: &Z, q: &Z, tvar: bool, a: &[i64], verbose: bool) -> (bool, bool) {
    let (dp, dq) = delta_of(kk, p, q);
    let truth = partition(a);
    let (inst, info, hyp) = build(kk, p, q, a, tvar);
    if verbose { println!("INSTANCE K={} eps={}/{} delta={}/{} a={:?} partition={} tvar={}\n  {}", kk, p, q, dp, dq, a, truth, tvar, info); }
    let (r, n1) = decide(&inst, &dp, &dq, false);
    let wv = if r { let (tn, td) = WIT.with(|w| w.borrow().clone()).unwrap(); verify_witness(&inst, &tn, &td, &dp, &dq) } else { true };
    let (rs, n2) = decide(&inst, &dp, &dq, true);
    let mut ns = inst.clone(); ns.use_sum = false;
    let (rc, _) = decide(&ns, &dp, &dq, false);
    let wc = if rc { let (tn, td) = WIT.with(|w| w.borrow().clone()).unwrap(); verify_witness(&ns, &tn, &td, &dp, &dq) } else { false };
    // control: perturb one a_i by +1 in the SUM coefficient only (beta_1 += kappa*n_1 share): instance of the neighbouring PARTITION input, same moduli
    let ok = r == truth && rc && (!tvar || rs == truth) && hyp && wv && wc;
    println!("RESULT K={} delta={}/{} tvar={} a={:?} partition={} closed={} strict={} nosum_control={} witness_verified={} hyp={} |V|={} bits={} nodes={},{} {}", kk, dp, dq, tvar, a, truth, r, rs, rc, wv && wc, hyp, inst.size().0, inst.size().1, n1, n2, if ok { "AGREE" } else { "DISAGREE" });
    (ok, truth)
}

fn run_gap(kk: u32, p: &Z, q: &Z, p2: &Z, q2: &Z, kappa: Option<Z>, a: &[i64], verbose: bool) -> (bool, bool) {
    let (d1, e1) = delta_of(kk, p, q); let (d2, e2) = delta_of(kk, p2, q2);
    let truth = partition(a);
    let (inst, info, hyp) = build_gap(kk, p, q, p2, q2, kappa, a);
    if verbose { println!("GAPINSTANCE K={} delta={}/{} delta'={}/{} a={:?} partition={}\n  {}", kk, d1, e1, d2, e2, a, truth, info); }
    let (hi, n1) = decide(&inst, &d1, &e1, false);
    let wv = if hi { let (tn, td) = WIT.with(|w| w.borrow().clone()).unwrap(); verify_witness(&inst, &tn, &td, &d1, &e1) } else { true };
    let (his, _) = decide(&inst, &d1, &e1, true);
    let (lo, n2) = decide(&inst, &d2, &e2, false);
    let mut ns = inst.clone(); ns.use_sum = false;
    let (c, _) = decide(&ns, &d1, &e1, false);
    // non-vacuity: far lower threshold 1/M - 2 g eps (outside the theorem), if positive margin
    let g = z(kk as i64 + 2); let p3 = z(2) * &g * p; let mm = z(kk as i64 + 1);
    let ex = if &p3 * &mm < *q { let (d3, e3) = delta_of(kk, &p3, q); match decide_cap(&inst, &d3, &e3, false, 3000) { Some(x) => format!("{}", x.0), None => "n/a(cap)".to_string() } } else { "n/a".to_string() };
    let ok = hi == truth && lo == truth && c && hyp && wv;
    println!("GAPRESULT K={} delta={}/{} delta'={}/{} a={:?} partition={} at_delta={} strict_at_delta={} at_delta'={} nosum_control={} far_lower={} witness_verified={} hyp={} |V|={} bits={} nodes={},{} {}", kk, d1, e1, d2, e2, a, truth, hi, his, lo, c, ex, wv, hyp, inst.size().0, inst.size().1, n1, n2, if ok { "AGREE" } else { "DISAGREE" });
    (ok, truth)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let zi = |s: &String| -> Z { s.parse::<Z>().unwrap() };
    match args[1].as_str() {
        "selftest" => selftest(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap(), args.get(5).map_or(3, |x| x.parse().unwrap())),
        "chain" => chain(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap()),
        "chainx" => {
            // Extended Chain lemma (extended): depth k >= 1, 0 < eps < 2/(M(M+2)) (i.e. 1/(K+3) < delta < 1/(K+1)): formula exact, no exceptional points.
            // Control: at eps = 2/(M(M+2)) exactly (delta = 1/(K+3)) the formula must FAIL (points b/(M+2) survive every depth).
            let kmax: u32 = args[2].parse().unwrap(); let dmax: u32 = args[3].parse().unwrap();
            let (mut cases, mut fails, mut ctl, mut ctl_n) = (0, 0, 0, 0);
            for kk in 1..=kmax {
                let mm = kk as i64 + 1; let g = z(kk as i64 + 2);
                // eps = fn/fd * 2/(M(M+2))
                let facs: Vec<(i64, i64)> = vec![(999, 1000), (99, 100), (9, 10), (3, 4), (3, 5), (mm + 2, 2 * (mm + 1)), (1, 3), (1, 50), (1, 1)];
                for (fnn, fd) in facs.iter() {
                    let p0 = z(2 * fnn); let q0 = z(*fd) * z(mm * (mm + 2)); let gg = p0.gcd(&q0); let (p, q) = (&p0 / &gg, &q0 / &gg);
                    let dp = &q - &p * z(mm); let dq = z(mm) * &q;
                    for depth in 1..=dmax {
                        let y = yset(kk, &g, depth, &dp, &dq, false);
                        let same = merge(y.iv) == predicted(kk, &g, depth, &p, &q, false, false);
                        if *fnn == 1 && *fd == 1 { ctl_n += 1; if !same { ctl += 1; } } else { cases += 1; if !same { fails += 1; println!("CHAINX-FAIL K={} eps={}/{} depth={}", kk, p, q, depth); } }
                    }
                }
            }
            println!("CHAINX K=1..{} depth 1..{} eps in {{.999,.99,.9,.75,.6,old endpoint,1/3,1/50}} x 2/(M(M+2)): cases={} FAILS={} | control at eps = 2/(M(M+2)) exactly: formula differs in {}/{}", kmax, dmax, cases, fails, ctl, ctl_n);
        }
        "scan" => {
            // exploratory: largest eps = (f/1000)/(M(M+1)) for which the Chain-lemma formula (depth 1..3, no exceptional points) is still exact
            for kk in 1..=12u32 {
                let mm = kk + 1; let g = z(kk as i64 + 2);
                let mut okv: Vec<i64> = Vec::new(); let mut bad: Vec<i64> = Vec::new();
                let mut f = 1000i64;
                while f <= 2400 {
                    let p0 = z(f); let q0 = z(1000) * z((mm * (mm + 1)) as i64); let gg = p0.gcd(&q0); let (p, q) = (&p0 / &gg, &q0 / &gg);
                    let dp = &q - &p * z(mm as i64); let dq = z(mm as i64) * &q;
                    if dp <= Z::zero() { break; }
                    let mut all = true;
                    for depth in 1..=3u32 { let y = yset(kk, &g, depth, &dp, &dq, false); if merge(y.iv) != predicted(kk, &g, depth, &p, &q, false, false) { all = false; } }
                    if all { okv.push(f); } else { bad.push(f); }
                    f += 5;
                }
                println!("SCAN K={} formula exact (depth 1..3) for f/1000 in [1000..{}] contiguous={} first failing f={:?} (eps = f/1000 /(M(M+1)))", kk, okv.last().unwrap_or(&0), bad.first().map_or(true, |b| okv.iter().all(|o| o < b)), bad.first());
            }
        }
        "red" => { let a: Vec<i64> = args[6..].iter().map(|s| s.parse().unwrap()).collect(); run_red(args[2].parse().unwrap(), &zi(&args[3]), &zi(&args[4]), args[5] == "tvar", &a, true); }
        "redbatch" => {
            // redbatch K p q std|tvar m amax
            let kk: u32 = args[2].parse().unwrap(); let (p, q) = (zi(&args[3]), zi(&args[4])); let tv = args[5] == "tvar";
            let (mut n, mut agree, mut yes) = (0, 0, 0);
            for a in multisets(args[6].parse().unwrap(), args[7].parse().unwrap()) { let (ok, t) = run_red(kk, &p, &q, tv, &a, false); n += 1; if ok { agree += 1; } if t { yes += 1; } }
            println!("BATCH red K={} eps={}/{} {} m={} amax={} instances={} agree={} disagree={} yes={} no={}", kk, p, q, args[5], args[6], args[7], n, agree, n - agree, yes, n - yes);
            CTL.with(|c| { let c = c.borrow(); println!("DEPTHS closed forms == least-k definitions in {} builds (asserted); controls (wrong formula differs): k_i by clog {}/{}, k_u by log {}/{}, k_0 by clog(Y_0) {}/{}", c.0, c.1, c.0, c.2, c.0, c.3, c.0); });
        }
        "gap" => { let kap = if args[7] == "exact" { None } else { Some(zi(&args[7])) }; let a: Vec<i64> = args[8..].iter().map(|s| s.parse().unwrap()).collect(); run_gap(args[2].parse().unwrap(), &zi(&args[3]), &zi(&args[4]), &zi(&args[5]), &zi(&args[6]), kap, &a, true); }
        "gapbatch" => {
            // gapbatch K p q p2 q2 exact|kappa m amax
            let kk: u32 = args[2].parse().unwrap(); let kap = if args[7] == "exact" { None } else { Some(zi(&args[7])) };
            let (mut n, mut agree, mut yes) = (0, 0, 0);
            for a in multisets(args[8].parse().unwrap(), args[9].parse().unwrap()) { let (ok, t) = run_gap(kk, &zi(&args[3]), &zi(&args[4]), &zi(&args[5]), &zi(&args[6]), kap.clone(), &a, n == 0); n += 1; if ok { agree += 1; } if t { yes += 1; } }
            println!("BATCH gap K={} eps={}/{} eps'={}/{} kappa={} m={} amax={} instances={} agree={} disagree={} yes={} no={}", kk, args[3], args[4], args[5], args[6], args[7], args[8], args[9], n, agree, n - agree, yes, n - yes);
            CTL.with(|c| println!("GAPDEPTHS closed forms == least-k definitions in {} builds (asserted)", c.borrow().0));
        }
        _ => panic!("mode"),
    }
}
