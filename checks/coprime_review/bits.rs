// Bit lengths of the full coprime reduction (gap theorem K=1 construction + lifting). Own bignum, integers only.
use std::cmp::Ordering;

#[derive(Clone, Debug)]
pub struct Big(Vec<u32>); // little endian, no trailing zeros (zero = empty)
impl Big {
    pub fn from(mut x: u128) -> Big { let mut v = vec![]; while x > 0 { v.push((x & 0xFFFF_FFFF) as u32); x >>= 32; } Big(v) }
    fn norm(mut self) -> Big { while let Some(&0) = self.0.last() { self.0.pop(); } self }
    pub fn mul_small(&self, k: u32) -> Big { let mut c: u64 = 0; let mut o = Vec::with_capacity(self.0.len() + 1); for &d in &self.0 { let t = d as u64 * k as u64 + c; o.push(t as u32); c = t >> 32; } if c > 0 { o.push(c as u32); } Big(o).norm() }
    pub fn add_small(&self, k: u32) -> Big { self.add(&Big::from(k as u128)) }
    pub fn add(&self, o: &Big) -> Big { let n = self.0.len().max(o.0.len()); let mut r = Vec::with_capacity(n + 1); let mut c = 0u64; for i in 0..n { let t = *self.0.get(i).unwrap_or(&0) as u64 + *o.0.get(i).unwrap_or(&0) as u64 + c; r.push(t as u32); c = t >> 32; } if c > 0 { r.push(c as u32); } Big(r).norm() }
    pub fn sub(&self, o: &Big) -> Big { assert!(self.cmp(o) != Ordering::Less); let mut r = Vec::with_capacity(self.0.len()); let mut b = 0i64; for i in 0..self.0.len() { let mut t = self.0[i] as i64 - *o.0.get(i).unwrap_or(&0) as i64 - b; if t < 0 { t += 1 << 32; b = 1; } else { b = 0; } r.push(t as u32); } Big(r).norm() }
    pub fn mulb(&self, o: &Big) -> Big { if self.0.is_empty() || o.0.is_empty() { return Big(vec![]); } let mut r = vec![0u32; self.0.len() + o.0.len()]; for i in 0..self.0.len() { let mut c = 0u64; for j in 0..o.0.len() { let t = self.0[i] as u64 * o.0[j] as u64 + r[i + j] as u64 + c; r[i + j] = t as u32; c = t >> 32; } let mut k = i + o.0.len(); while c > 0 { let t = r[k] as u64 + c; r[k] = t as u32; c = t >> 32; k += 1; } } Big(r).norm() }
    pub fn cmp(&self, o: &Big) -> Ordering { if self.0.len() != o.0.len() { return self.0.len().cmp(&o.0.len()); } for i in (0..self.0.len()).rev() { if self.0[i] != o.0[i] { return self.0[i].cmp(&o.0[i]); } } Ordering::Equal }
    pub fn bitlen(&self) -> usize { match self.0.last() { None => 0, Some(&t) => (self.0.len() - 1) * 32 + (32 - t.leading_zeros() as usize) } }
}
fn pow3(k: u32) -> Big { let mut b = Big::from(1); for _ in 0..k { b = b.mul_small(3); } b }

pub fn run(a: &[String]) {
    // args: m a1..am  p q (eps0 = p/q)  p0p q0p (eps0' = p/q)   ; K=1 construction (M=2,g=3)
    let m: usize = a[0].parse().unwrap(); let av: Vec<u128> = (0..m).map(|i| a[1 + i].parse().unwrap()).collect();
    let rd = |i: usize| -> u128 { a[1 + m + i].parse().unwrap() };
    let (p0, q0, pp, qp) = (rd(0), rd(1), rd(2), rd(3));
    fn g(a: u128, b: u128) -> u128 { if b == 0 { a } else { g(b, a % b) } }
    let gg = g(p0, q0); let (p, q) = (p0 / gg, q0 / gg);
    // lambda = eps0'/eps0 = (pp q)/(qp p) = la/lb
    let (mut la, mut lb) = (pp * q, qp * p); let gl = g(la, lb); la /= gl; lb /= gl;
    assert!(la < 3 * lb && la >= lb, "need 1 <= lambda < 3");
    let asum: u128 = av.iter().sum(); let tt = asum + q; // T = A + q
    let mu = m as u128;
    // S = ceil(3 R0) + m, R0 = 2 la m /(3 lb - la)
    let den = 3 * lb - la; let num = 3 * 2 * la * mu; let s_big = (num + den - 1) / den + mu;
    // kappa = 12 * S!
    let mut kappa = Big::from(12); for i in 2..=s_big as u32 { kappa = kappa.mul_small(i); }
    let tk = kappa.mul_small(tt as u32); // T*kappa  (T small)
    // k_*: least k>=1 with 3^k q (3 lb - la) >= 4 la m p T kappa
    let rhs = tk.mulb(&Big::from(4 * la * mu * p)); let mut k_star = 1u32; let mut pk = pow3(1);
    loop { let lhs = pk.mulb(&Big::from(q * den)); if lhs.cmp(&rhs) != Ordering::Less { break; } k_star += 1; pk = pk.mul_small(3); }
    // ceil(R) = ceil(3^k q /(2 p T kappa))
    let base = tk.mulb(&Big::from(2 * p)); let target = pk.mulb(&Big::from(q)); let mut rc: u32 = 1;
    loop { if base.mul_small(rc).cmp(&target) != Ordering::Less { break; } rc += 1; }
    // m_i
    let mut mi: Vec<Big> = vec![]; for i in 0..m { let s = rc + i as u32; mi.push(tk.mul_small(s).add_small(1)); }
    let mut lbig = Big::from(1); for x in &mi { lbig = lbig.mulb(x); }
    let mut cs: Vec<Big> = vec![]; for i in 0..m { let mut c = Big::from(2); for j in 0..m { if j != i { c = c.mulb(&mi[j]); } } cs.push(c); }
    let mut u = lbig.clone(); for i in 0..m { let beta = kappa.mul_small((av[i] as u32) * (rc + i as u32)); u = u.add(&beta.mulb(&cs[i])); }
    // k_u : least k with 4 T la p <= lb q 3^k
    let lhs_u = Big::from(4 * tt * la * p); let mut k_u = 1u32; let mut p3 = pow3(1); loop { if lhs_u.cmp(&p3.mulb(&Big::from(lb * q))) != Ordering::Greater { break; } k_u += 1; p3 = p3.mul_small(3); }
    // k_0 : least k with 36 T la p < lb q 3^k and 16 la p < (3 lb - la) q 3^k
    let a1 = Big::from(36 * tt * la * p); let a2 = Big::from(16 * la * p); let mut k0 = 1u32; let mut p3 = pow3(1);
    loop { let c1 = a1.cmp(&p3.mulb(&Big::from(lb * q))) == Ordering::Less; let c2 = a2.cmp(&p3.mulb(&Big::from(den * q))) == Ordering::Less; if c1 && c2 { break; } k0 += 1; p3 = p3.mul_small(3); }
    // r from the proof: smallest r with (2 + 3^-r) eps' <= eps0'; eps' passed via env-free 5th/6th numbers? use eps'=eps (case (a)) given as args after
    let ep: u128 = a[1 + m + 4].parse().unwrap(); let eq: u128 = a[1 + m + 5].parse().unwrap(); // eps' = ep/eq
    let mut r = 0u32; loop { // (2*3^r+1) ep/(3^r eq) <= pp/qp  <=>  (2*3^r+1) ep qp <= 3^r pp eq
        let t = pow3(r); let l = t.mul_small(2).add_small(1).mulb(&Big::from(ep * qp)); let rr = t.mulb(&Big::from(pp * eq)); if l.cmp(&rr) != Ordering::Greater { break; } r += 1; }
    let k0p = k0 + r + 1;
    // chain list
    let mut chains: Vec<(Big, u32)> = vec![(lbig.clone(), k0p)]; for i in 0..m { chains.push((cs[i].clone(), k_star)); } chains.push((u.clone(), k_u));
    let mut aset: Vec<Big> = vec![]; for (c, k) in &chains { let mut x = c.clone(); for _ in 0..=*k { aset.push(x.clone()); x = x.mul_small(3); } }
    aset.sort_by(|x, y| x.cmp(y)); let before = aset.len(); aset.dedup_by(|x, y| x.cmp(y) == Ordering::Equal);
    let mut sumbits: u64 = 0; let na = aset.len();
    for i in 0..na { for j in i + 1..na { sumbits += aset[j].sub(&aset[i]).bitlen() as u64; } }
    let maxa = aset.last().unwrap().bitlen();
    println!("PARTITION m={} a={:?}  eps0={}/{} eps0'={}/{} eps'={}/{}  lambda={}/{}  r={}", m, av, p, q, pp, qp, ep, eq, la, lb, r);
    println!("  T={} S={} kappa bits={} s_1={}  m_i bits ~{}  L bits={}  u bits={}", tt, s_big, kappa.bitlen(), rc, mi[0].bitlen(), lbig.bitlen(), u.bitlen());
    println!("  depths: k*={} k_u={} k0={} k0'={}  |A| = {} (before dedup {}), max A bits = {}", k_star, k_u, k0, k0p, na, before, maxa);
    println!("  #pairs {}; sum of bit lengths of the differences (upper bound on bits of the product) = {}  (~{} MB as a binary number)", (na as u64) * (na as u64 - 1) / 2, sumbits, sumbits / 8_000_000);
    println!("  Q = 2 L ceil(1/(eps-eps0)) prod(diffs): bits <= {}; largest lifted speed Q*maxA+1 bits <= {}", 1 + lbig.bitlen() as u64 + 20 + sumbits, 1 + lbig.bitlen() as u64 + 20 + sumbits + maxa as u64);
}
