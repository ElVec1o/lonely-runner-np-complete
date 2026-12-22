// util: checked arithmetic, rng, number theory, small bignum
use std::cmp::Ordering;
#[macro_export]
macro_rules! cm { ($a:expr,$b:expr)=>{ (($a) as u128).checked_mul(($b) as u128).expect("OVERFLOW mul") } }
#[macro_export]
macro_rules! ca { ($a:expr,$b:expr)=>{ (($a) as u128).checked_add(($b) as u128).expect("OVERFLOW add") } }

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 { let mut x=self.0; x^=x>>12; x^=x<<25; x^=x>>27; self.0=x; x.wrapping_mul(0x2545F4914F6CDD1D) }
    pub fn below(&mut self, n: u64) -> u64 { self.next() % n }
    pub fn range(&mut self, lo: u64, hi: u64) -> u64 { lo + self.below(hi - lo + 1) }
}
pub fn gcd(a: u128, b: u128) -> u128 { if b==0 {a} else {gcd(b, a%b)} }
pub fn ilog(g: u128, y: u128) -> u32 { assert!(y>=1 && g>=2); let mut k=0; let mut p=1u128; while let Some(np)=p.checked_mul(g) { if np<=y {p=np;k+=1} else {break} } k }
pub fn clog(g: u128, y: u128) -> u32 { assert!(g>=2); let mut k=0; let mut p=1u128; while p<y { p=cm!(p,g); k+=1; } k }
pub fn is_pow(g: u128, y: u128) -> bool { let mut p=1u128; loop { if p==y {return true} if p>y {return false} match p.checked_mul(g){Some(n)=>p=n,None=>return false} } }
pub fn cdiv(a: u128, b: u128) -> u128 { (a + b - 1) / b }
pub fn sieve(n: usize) -> Vec<u64> { let mut s=vec![true;n+1]; s[0]=false; if n>=1 {s[1]=false;} let mut i=2; while i*i<=n { if s[i] { let mut j=i*i; while j<=n { s[j]=false; j+=i; } } i+=1; } (0..=n).filter(|&i| s[i]).map(|i| i as u64).collect() }
pub fn is_prime(n: u128) -> bool { if n<2 {return false} let mut d=2u128; while d*d<=n { if n%d==0 {return false} d+=1; } true }
pub fn factor_primes(mut n: u128) -> Vec<u128> { let mut v=vec![]; let mut d=2u128; while d*d<=n { if n%d==0 { v.push(d); while n%d==0 {n/=d;} } d+=1; } if n>1 {v.push(n);} v }
pub fn phi(n: u128) -> u128 { let mut r=n; for p in factor_primes(n) { r = r/p*(p-1); } r }
pub fn floor_log2(x: u128) -> u32 { 127 - x.leading_zeros() }
pub fn ceil_log2(x: u128) -> u32 { if x<=1 {0} else {floor_log2(x-1)+1} }
pub fn powmod(mut b: u128, mut e: u128, m: u128) -> u128 { let mut r=1%m; b%=m; while e>0 { if e&1==1 { r=mulmod(r,b,m);} b=mulmod(b,b,m); e>>=1;} r }
pub fn mulmod(a: u128, b: u128, m: u128) -> u128 { // safe for m < 2^64 ; else checked
    cm!(a%m, b%m) % m }

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Big(pub Vec<u32>);
impl Big {
    pub fn from(mut x: u128) -> Big { let mut v=vec![]; while x>0 { v.push((x & 0xffff_ffff) as u32); x >>= 32; } Big(v) }
    pub fn trim(mut self) -> Big { while let Some(&0)=self.0.last() { self.0.pop(); } self }
    pub fn mul(&self, o: &Big) -> Big {
        if self.0.is_empty() || o.0.is_empty() { return Big(vec![]); }
        let mut r=vec![0u64; self.0.len()+o.0.len()+1];
        for (i,&a) in self.0.iter().enumerate() { let mut carry=0u64; for (j,&b) in o.0.iter().enumerate() {
            let cur = r[i+j] + (a as u64)*(b as u64) + carry; r[i+j]=cur & 0xffff_ffff; carry=cur>>32; }
            let mut k=i+o.0.len(); while carry>0 { let cur=r[k]+carry; r[k]=cur&0xffff_ffff; carry=cur>>32; k+=1; } }
        Big(r.into_iter().map(|x| x as u32).collect()).trim()
    }
    pub fn mul_u64(&self, x: u64) -> Big { self.mul(&Big::from(x as u128)) }
    pub fn mul_small_inplace(&mut self, x: u32) { let mut carry=0u64; for l in self.0.iter_mut() { let cur=(*l as u64)*(x as u64)+carry; *l=(cur&0xffff_ffff) as u32; carry=cur>>32; } if carry>0 { self.0.push(carry as u32); } }
    pub fn add(&self, o: &Big) -> Big { let n=self.0.len().max(o.0.len()); let mut r=Vec::with_capacity(n+1); let mut c=0u64; for i in 0..n { let a=*self.0.get(i).unwrap_or(&0) as u64; let b=*o.0.get(i).unwrap_or(&0) as u64; let s=a+b+c; r.push((s&0xffff_ffff) as u32); c=s>>32; } if c>0 {r.push(c as u32);} Big(r).trim() }
    pub fn cmpb(&self, o: &Big) -> Ordering { if self.0.len()!=o.0.len() { return self.0.len().cmp(&o.0.len()); } for i in (0..self.0.len()).rev() { if self.0[i]!=o.0[i] { return self.0[i].cmp(&o.0[i]); } } Ordering::Equal }
    pub fn le(&self, o: &Big) -> bool { self.cmpb(o)!=Ordering::Greater }
    pub fn lt(&self, o: &Big) -> bool { self.cmpb(o)==Ordering::Less }
    pub fn bits(&self) -> u64 { match self.0.last() { None=>0, Some(&t)=> (self.0.len() as u64 -1)*32 + (32 - t.leading_zeros() as u64) } }
    pub fn pow(&self, mut e: u64) -> Big { let mut r=Big::from(1); let mut b=self.clone(); while e>0 { if e&1==1 { r=r.mul(&b);} e>>=1; if e>0 { b=b.mul(&b);} } r }
    pub fn sub1(&self) -> Big { // self-1, self>=1
        let mut r=self.0.clone(); for i in 0..r.len() { if r[i]>0 { r[i]-=1; break } else { r[i]=0xffff_ffff; } } Big(r).trim() }
    pub fn sub(&self, o: &Big) -> Big { assert!(o.le(self)); let mut r=self.0.clone(); let mut borrow=0i64; for i in 0..r.len() { let a=r[i] as i64; let b=*o.0.get(i).unwrap_or(&0) as i64; let mut d=a-b-borrow; if d<0 { d+=1<<32; borrow=1;} else {borrow=0;} r[i]=d as u32; } Big(r).trim() }
}
impl Big {
    pub fn mod_small(&self, m: u64) -> u64 { let mut r=0u128; for &l in self.0.iter().rev() { r=((r<<32)|l as u128)%(m as u128); } r as u64 }
}
