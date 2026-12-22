use crate::util::*;
use crate::{cm,ca};
use std::collections::{HashMap,HashSet};

pub struct Fixed { pub c1:u128, pub c2:u128, pub ls:Vec<u128>, pub p:u128, pub q:u128, pub phic2:u128, pub rn:u128 /* rho' = rn/c2 */ }
pub fn fixed(c1:u128,c2:u128)->Fixed {
    assert!(c1>c2 && gcd(c1,c2)==1);
    let rn = (c1-c2).min(c2);
    let mut ls=vec![]; let mut prod_l=1u128; let mut prod_l1=1u128; let mut cand=2u128;
    loop { // c2 * prod(l-1) < rn * prod(l)  <=> prod(1-1/l) < rn/c2
        if !ls.is_empty() && cm!(c2,prod_l1) < cm!(rn,prod_l) { break }
        while !is_prime(cand) || c2%cand==0 { cand+=1; }
        ls.push(cand); prod_l=cm!(prod_l,cand); prod_l1=cm!(prod_l1,cand-1); cand+=1;
    }
    let pp=prod_l; let ph=phi(c2); let mut q=1u128; for _ in 0..ph { q=cm!(q,pp); }
    assert!(q%c2==1%c2);
    Fixed{c1,c2,ls,p:pp,q,phic2:ph,rn}
}
pub fn first_odd_primes_not(ls:&[u128], nu:usize)->Vec<u128> {
    let mut v=vec![]; let mut c=3u128; while v.len()<nu { if is_prime(c) && !ls.contains(&c) { v.push(c);} c+=2; } v }
pub fn crt(res:&[(u128,u128)])->u128 { let mut r=0u128; let mut step=1u128; for &(p,x) in res { while r%p!=x%p { r=ca!(r,step);} step=cm!(step,p);} r }

pub struct Sys { pub h:u128, pub primes:Vec<u128>, pub pairs:Vec<(u128,u128)>, pub e0:u128, pub x0:u128 }

pub fn sys_sec8(fx:&Fixed, nu:usize, clauses:&[Vec<i32>])->Sys {
    let primes=first_odd_primes_not(&fx.ls,nu);
    let mut pairs=vec![]; let mut e0:u128=0;
    for &p in &primes { e0+=p-2; for r in 3..p { pairs.push((r,p)); } }
    let m=clauses.len() as u128; e0+=m;
    for cl in clauses { assert!(cl.len()==3);
        let mut res=vec![]; let mut q=1u128;
        for &lit in cl { let v=(lit.abs()-1) as usize; let p=primes[v]; res.push((p, if lit>0 {1} else {2})); q*=p; }
        // distinct variables
        let r=crt(&res); assert!(r%q==r); pairs.push((r,q));
    }
    let pn=*primes.last().unwrap(); let j=fx.ls.len() as u128;
    let x0=cm!(cm!(pn,pn),pn).saturating_add(2).max(cm!(2*fx.c2, j+e0+2)+1);
    let mut h=1u128; while h<x0 { h=cm!(h,fx.q); }
    // sanity: h = Q^e with Q^(e-1) < X0 <= h
    Sys{h,primes,pairs,e0,x0}
}

pub struct Built { pub h:u128, pub m:u128, pub l:u128, pub ml:u128, pub vz:Vec<u128>, pub vx:Vec<u128>, pub vref:Vec<u128>, pub nclock:u128,
    pub v0:Vec<u128>, pub pad:Vec<u128>, pub full:Vec<u128>, pub v0_len:usize, pub cm_:u128, pub ok_count:bool, pub ref1:usize, pub ref2:usize }

pub fn build(h:u128,c1:u128,c2:u128,primes:&[u128],pairs:&[(u128,u128)],ls:Option<&[u128]>, with_ref:bool)->Built {
    let m=h-1; let kk=h-2; let mut pr=1u128; for &p in primes { pr=cm!(pr,p);} let l=cm!(h,pr); let ml=cm!(m,l);
    assert!(m%c2==0, "c2 !| M"); let cmm = c1*m/c2;
    let mut all:Vec<u128>=vec![];
    for j in 1..=kk { all.push(cm!(j,l)); }
    let mut vref=vec![]; let mut ref1=0; let mut ref2=0;
    if with_ref {
    for b in 2..h { if 2*b>=h {break}
        let cop = gcd(b,h)==1;
        if let Some(ls)=ls { let c2_ = ls.iter().all(|&x| b%x!=0); assert!(c2_==cop, "coprime test disagrees"); }
        if cop { vref.push(cm!(cm!(b,m),pr)); ref1+=1; } }
    for &lp in &factor_primes(h) { if lp<h { if let Some(ls)=ls { assert!(ls.contains(&lp)); } vref.push(cm!(cm!(m,h/lp),pr)); ref2+=1; } }
    }
    let mut vz=vec![]; for &p in primes { vz.push(cm!(cm!(m,h),pr/p)); }
    let mut vx=vec![];
    for &(r,q) in pairs { assert!(q>=2 && q<=m-1 && pr%q==0 && gcd(r,q)==1);
        let mut cs=vec![]; for t in 0..q { let c=1+h*t; if (c%q)*(r%q)%q==1 { cs.push(c); } }
        assert!(cs.len()==1, "c_rq not unique/exists"); let c=cs[0]; assert!(c%h==1 && c<h*q);
        vx.push(cm!(cm!(c,m),pr/q)); }
    for v in vz.iter().chain(vx.iter()).chain(vref.iter()) { all.push(*v); }
    all.sort(); all.dedup(); let v0=all; let v0_len=v0.len();
    assert!(*v0.last().unwrap() < ml || *v0.last().unwrap()==kk*l, "nonclock >= ML");
    let a:i128 = cmm as i128 - 1 - v0_len as i128; assert!(a>=0, "|V0| > cM-1");
    let a=a as u128;
    // padding (closed form) vs sequential enumeration
    let mut pad=vec![]; let mut x=m+1; let mut seq=vec![];
    while (seq.len() as u128)<a { if x%m!=0 { seq.push(x);} x+=1; }
    for r in 1..=a { let j=m+r+(r-1)/kk; assert!(j==seq[(r-1) as usize], "padding formula != sequential"); assert!(j%m!=0 && j>m); pad.push(cm!(j,l)); }
    let mut full=v0.clone(); full.extend(pad.iter()); full.sort(); let n1=full.len(); full.dedup();
    let ok_count = n1==full.len() && (full.len() as u128)+1==cmm;
    let mut vzs=vz.clone(); vzs.sort(); vzs.dedup(); let mut vxs=vx.clone(); vxs.sort(); vxs.dedup();
    Built{h,m,l,ml,vz:vzs,vx:vxs,vref,nclock:kk,v0,pad,full,v0_len,cm_:cmm,ok_count,ref1,ref2}
}

pub fn solutions_count(primes:&[u128], pairs:&[(u128,u128)], with_z:bool)->u128 {
    let mut pr=1u128; for &p in primes {pr*=p;}
    let mut g:HashMap<u128,HashSet<u128>>=HashMap::new(); for &(r,q) in pairs { g.entry(q).or_default().insert(r%q); }
    let groups:Vec<(u128,HashSet<u128>)>=g.into_iter().collect();
    let mut cnt=0u128;
    'x: for x in 0..pr { if with_z { for &p in primes { if x%p==0 { continue 'x } } }
        for (q,s) in &groups { if s.contains(&(x%q)) { continue 'x } }
        cnt+=1; }
    cnt
}

// ---- deciders ----
// delta = 1/M : exists N in [0,L) with all non-clock constraint speeds satisfying ||N v/(ML)|| >= 1/M  (clock and padding reduce to gcd(N',M)=1)
pub fn decide_1m(b:&Built, order:&[&Vec<u128>])->Option<u128> {
    let (l,ml,m)=(b.l,b.ml,b.m);
    'n: for n in 0..l { for lst in order { for &v in lst.iter() { let r=cm!(n,v)%ml; if r<l || r>cm!(m-1,l) { continue 'n } } } return Some(n) }
    None
}
pub fn witness_check_1m(b:&Built, n:u128)->bool {
    // lift N to N' coprime to M with N' = N mod L, then test every speed of the full set exactly
    let mut nn=n; let mut tries=0; while gcd(nn,b.m)!=1 { nn+=b.l; tries+=1; if tries>10_000_000 {return false} }
    for &v in &b.full { let r=cm!(nn%b.ml,v)%b.ml; if r<b.l || r>cm!(b.m-1,b.l) { return false } } true
}
// delta_* = 1/M - 1/M^3 : t=(s+sigma)/(ML), |sigma|<=1/M^2 (clock lemma); sigma'=M^2 sigma in [-1,1]
pub fn decide_star(ordered:&[u128], m:u128, ml:u128)->bool {
    let m2=m*m; let m3=cm!(m2,m);
    let (mi,mli,m3i,m2i)=(m as i128, ml as i128, m3 as i128, m2 as i128);
    'sc: for s in 0..ml { if gcd(s,m)!=1 {continue}
        let (mut lbn,mut lbd)=(-1i128,1i128); let (mut ubn,mut ubd)=(1i128,1i128);
        for &v in ordered { let r=(cm!(s,v)%ml) as i128; let vi=v as i128;
            let lo=(m2i-1)*mli - m3i*r; let hi=(m3i-m2i+1)*mli - m3i*r; let den=mi*vi;
            // lower bound lo/den ; upper bound hi/den
            if lo*lbd > lbn*den { lbn=lo; lbd=den; }
            if hi*ubd < ubn*den { ubn=hi; ubd=den; }
            if lbn*ubd > ubn*lbd { continue 'sc }
        }
        return true;
    }
    false
}
// independent brute force: exists t with ||t v|| >= P/Q for all v  (candidates left endpoints (sQ+P)/(Qv))
pub fn brute_ml_ge(vs:&[u128], pn:u128, pd:u128)->bool {
    for &v in vs { for s in 0..v { for &(num) in &[cm!(s,pd)+pn, cm!(s,pd)+pd-pn] {
        // t = num/(pd v)
        let den=cm!(pd,v); let mut ok=true;
        for &w in vs { let r=cm!(num,w)%den; let d=r.min(den-r); if cm!(d,pd) < cm!(pn,den) { ok=false; break } }
        if ok { return true } } } }
    false
}
pub fn sat_count(nu:usize, clauses:&[Vec<i32>])->u128 {
    let mut c=0u128; for a in 0u64..(1u64<<nu) { let mut ok=true; for cl in clauses { let mut sat=false; for &lit in cl { let v=(lit.abs()-1) as usize; let val=(a>>v)&1==1; if (lit>0)==val {sat=true;break} } if !sat {ok=false;break} } if ok {c+=1} } c }

pub fn modinv(a:u128,m:u128)->u128 { if m==1 {return 0} let (mut r0,mut r1)=(m as i128,(a%m) as i128); let (mut t0,mut t1)=(0i128,1i128);
    while r1!=0 { let q=r0/r1; let r2=r0-q*r1; r0=r1; r1=r2; let t2=t0-q*t1; t0=t1; t1=t2; } assert!(r0==1,"not invertible"); (((t0%(m as i128))+(m as i128))%(m as i128)) as u128 }
// exact decision at delta=1/M, search factored by CRT over (N mod h, N mod prod p); no use of the paper's structure theory:
// speeds in vref depend only on N mod h, speeds in vz only on N mod prod p, and vx on both (checked jointly).
pub fn decide_1m_fast(b:&Built)->Option<u128> {
    let (h,l,ml,m)=(b.h,b.l,b.ml,b.m); let pr=l/h; let lim=cm!(m-1,l);
    let ipr=modinv(pr%h,h); let ih=modinv(h%pr,pr);
    let ok=|n:u128,lst:&Vec<u128>|->bool { lst.iter().all(|&v| { let r=cm!(n,v)%ml; r>=l && r<=lim }) };
    let nu_=|u:u128|->u128 { cm!(pr,(cm!(u,ipr))%h) }; let nx_=|x:u128|->u128 { cm!(h,(cm!(x,ih))%pr) };
    let uok:Vec<u128>=(0..h).filter(|&u| ok(nu_(u),&b.vref)).collect();
    let xok:Vec<u128>=(0..pr).filter(|&x| ok(nx_(x),&b.vz)).collect();
    for &u in &uok { for &x in &xok { let n=(nu_(u)+nx_(x))%l; if ok(n,&b.vx) { return Some(n) } } }
    None
}
pub fn dec1(b:&Built)->Option<u128> { let f=decide_1m_fast(b); if b.l<=3_000_000 { let s=decide_1m(b,&[&b.vz,&b.vx,&b.vref]); assert!(f.is_some()==s.is_some(),"fast/slow decider disagree"); } f }
