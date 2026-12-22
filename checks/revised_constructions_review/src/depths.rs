use crate::util::*;
use crate::{cm,ca};

#[derive(Default, Debug)]
pub struct St { pub cases: u64, pub bad: u64,
  pub yi_nonexact: u64, pub yi_exact_pow: u64,
  pub yu_exact_pow: u64, pub yu_nonint: u64, pub yu_int_notpow: u64,
  pub y0_pow: u64, pub y0p1_pow: u64,
  pub ctl_ki_clog: u64, pub ctl_ku_log: u64, pub ctl_k0_noplus: u64, pub ctl_k0_logplus1: u64, pub ctl_ku_ceil_missing: u64 }

pub struct Par { pub k: u128, pub m: usize, pub a: u128, pub t: u128, pub p: u128, pub q: u128 }

pub fn case(pa: &Par, st: &mut St) {
    let (kk, m, aa, t, p, q) = (pa.k, pa.m, pa.a, pa.t, pa.p, pa.q);
    let mm = kk+1; let g = kk+2;
    assert!(gcd(p,q)==1 && p>=1 && q>=1);
    // hypothesis (E): 0 < p/q < 2/(M(M+2))  <=> p*M*(M+2) < 2q
    assert!(cm!(cm!(p,mm),mm+2) < 2*q, "E violated");
    assert!(t>=q && t>aa);
    let mut fact=1u128; for i in 1..=m as u128 { fact=cm!(fact,i); }
    let kappa = cm!(cm!(cm!(2*kk,kk+2),kk+1),fact);
    let mi: Vec<u128> = (1..=m as u128).map(|i| ca!(cm!(cm!(t,kappa),i),1)).collect();
    let mmax = mi[m-1];
    st.cases+=1;
    let qg = |k:u32| -> u128 { let mut r=q; for _ in 0..k { r=cm!(r,g);} r };
    // --- k_i: the unique k>=0 with 1 <= eta(k) M m_i < g  <=> q g^k <= p M m_i < q g^{k+1}
    for &m_i in &mi {
        let pmm = cm!(cm!(p,mm),m_i);
        let mut found=None; let mut k=0u32;
        loop { let lo=qg(k); let hi=cm!(lo,g); if lo<=pmm && pmm<hi {found=Some(k);break} if lo>pmm {break} k+=1; if k>400 {break} }
        let kdef = found.expect("k_i def not found");
        let yi = pmm/q; let kcl = ilog(g,yi);
        if kdef!=kcl { st.bad+=1; eprintln!("BAD k_i {:?}", (kk,m,aa,t,p,q)); }
        // lemma D1: k>=1
        if kdef<1 { st.bad+=1; }
        if pmm%q==0 { if is_pow(g,yi) { st.yi_exact_pow+=1 } } else { st.yi_nonexact+=1 }
        if clog(g,yi)!=kcl { st.ctl_ki_clog+=1 }
    }
    // --- k_u: least k with eta(k) <= 1/(2MT)  <=> 2 M T p <= q g^k
    let num_u = cm!(cm!(cm!(2,mm),t),p);
    let mut ku=0u32; while qg(ku) < num_u { ku+=1; }
    let yu = cdiv(num_u,q); let kucl = clog(g,yu);
    if ku!=kucl { st.bad+=1; eprintln!("BAD k_u {:?}", (kk,m,aa,t,p,q)); }
    if ku<1 {st.bad+=1}
    // D2 lower bound: eta(k_u) > 1/(2 g M T)  <=> q g^{k_u} < 2 g M T p ... i.e. 2 g M T p > q g^k
    if !(cm!(g,num_u) > qg(ku)) { st.bad+=1; eprintln!("BAD D2"); }
    if num_u%q==0 { if is_pow(g,yu) {st.yu_exact_pow+=1} else {st.yu_int_notpow+=1} } else { st.yu_nonint+=1 }
    if ilog(g,yu)!=kucl { st.ctl_ku_log+=1 }
    if yu/1 != 0 && clog(g, num_u/q)!=kucl { st.ctl_ku_ceil_missing+=1 } // floor instead of ceil in Y_u
    // --- k_0: least k with eta(k) < 1/(p K M^3 m_max)  <=> p^2 K M^3 m_max < q g^k
    let n0 = cm!(cm!(cm!(cm!(p,p),kk),cm!(cm!(mm,mm),mm)),mmax);
    let mut k0=0u32; while qg(k0) <= n0 { k0+=1; }
    let y0 = n0/q; let k0cl = clog(g,y0+1);
    if k0!=k0cl { st.bad+=1; eprintln!("BAD k_0 {:?}", (kk,m,aa,t,p,q)); }
    if k0<1 {st.bad+=1}
    // g^{k0-1} <= Y_0
    let mut gp=1u128; for _ in 0..k0.saturating_sub(1) { gp=cm!(gp,g); } if gp>y0 { st.bad+=1; eprintln!("BAD g^(k0-1)<=Y0"); }
    if is_pow(g,y0) { st.y0_pow+=1 }
    if is_pow(g,y0+1) { st.y0p1_pow+=1 }
    if y0>=1 && clog(g,y0)!=k0cl { st.ctl_k0_noplus+=1 }
    if y0>=1 && ilog(g,y0)+1!=k0cl { st.ctl_k0_logplus1+=1 }
}

pub fn run_depths(seed: u64) {
    let mut st=St::default(); let mut rng=Rng(seed);
    // (1) exhaustive small ranges
    for kk in 1u128..=6 { for m in 1usize..=3 { for &aa in &[1u128,2,3,5,8,13,21,34] { for q in 2u128..=120 { for p in 1u128..q {
        if gcd(p,q)!=1 {continue}
        let mm=kk+1; if !(p*mm*(mm+2) < 2*q) {continue}
        for &t in &[q*(aa+1), aa+q] { if t<q || t<=aa {continue}
            case(&Par{k:kk,m,a:aa,t,p,q}, &mut st); }
    }}}}}
    println!("exhaustive small: {:?}", st);
    // (2) random, larger
    for _ in 0..3_000_000u64 {
        let kk = rng.range(1,10) as u128; let m=rng.range(1,5) as usize; let aa=rng.range(1,200) as u128;
        let mm=kk+1; let q = rng.range(2,5000) as u128; let pmax=(2*q-1)/(mm*(mm+2)); if pmax<1 {continue}
        let p = rng.range(1,pmax as u64) as u128; if gcd(p,q)!=1 {continue}
        let t = match rng.below(3) { 0=>q*(aa+1), 1=>aa+q, _=> { let lo=q.max(aa+1); lo + rng.below(3_000_000) as u128 } };
        if t<q || t<=aa {continue}
        case(&Par{k:kk,m,a:aa,t,p,q}, &mut st);
    }
    println!("after random: {:?}", st);
    // (3) targeted: Y_u exact power of g (T not a multiple of q is not needed: q | 2MTp)
    let mut tg=0u64;
    for kk in 1u128..=10 { let mm=kk+1; let g=kk+2; for j in 1u32..=12 { let gj=g.pow(j); if gj < 2*mm {continue}
        for s in 1u128..=40 { let q=2*mm*s; let t=gj*s; // p=1
            if !(mm*(mm+2) < 2*q) {continue}
            for m in 1usize..=3 { for tt in [t, t+1, t-1] { if tt<q || tt<=3 {continue}
                // p=1 only for exact; neighbours test ceil
                case(&Par{k:kk,m,a:3,t:tt,p:1,q}, &mut st); tg+=1; } } } } }
    println!("targeted Y_u: {} cases", tg);
    // (4) targeted: Y_0 = g^j or g^j - 1 (T free, p in {1,2,3})
    let mut t0=0u64;
    for kk in 1u128..=8 { let mm=kk+1; let g=kk+2; for m in 1usize..=3 {
        let mut fact=1u128; for i in 1..=m as u128 {fact*=i}
        let kappa=2*kk*(kk+2)*(kk+1)*fact;
        for &p in &[1u128,2,3] { for &t in &[1_000_003u128, 3_141_592, 99_991, 4_000_037] {
            let mmax=t*kappa*(m as u128)+1; let n0=p*p*kk*mm*mm*mm*mmax;
            for j in 1u32..=30 { let gj=match g.checked_pow(j){Some(x)=>x,None=>break};
                let q0=n0/gj; for dq in [0i128,1,-1,2,-2] { let q=(q0 as i128+dq); if q<2 {continue} let q=q as u128;
                    if gcd(p,q)!=1 {continue} if !(p*mm*(mm+2) < 2*q) {continue} if t<q || t<=3 {continue}
                    case(&Par{k:kk,m,a:3,t,p,q}, &mut st); t0+=1; }
                let q1=n0/(gj-1).max(1); for dq in [0i128,1,-1] { let q=(q1 as i128+dq); if q<2 {continue} let q=q as u128;
                    if gcd(p,q)!=1 {continue} if !(p*mm*(mm+2) < 2*q) {continue} if t<q || t<=3 {continue}
                    case(&Par{k:kk,m,a:3,t,p,q}, &mut st); t0+=1; }
            } } } } }
    println!("targeted Y_0: {} cases", t0);
    println!("FINAL depths: {:?}", st);
    println!("RESULT depths: mismatches(bad)={} ; boundary classes hit: Y_u exact power={}, Y_0 exact power={}, Y_0+1 exact power={}, Y_i exact power={}", st.bad, st.yu_exact_pow, st.y0_pow, st.y0p1_pow, st.yi_exact_pow);
    println!("CONTROLS (must be >0 to be meaningful): k_i by clog differs in {}, k_u by log differs in {}, k_u by floor (no ceil) differs in {}, k_0 by clog(Y_0) (no +1) differs in {}, k_0 by log(Y_0)+1 differs in {}", st.ctl_ki_clog, st.ctl_ku_log, st.ctl_ku_ceil_missing, st.ctl_k0_noplus, st.ctl_k0_logplus1);
}

// ---- gap reduction depths (Section 7): T=A+q, kappa=2K(K+1)(K+2)S!
pub fn run_gap(seed: u64) {
    let mut rng=Rng(seed); let mut cases=0u64; let mut bad=0u64; let mut ctl_star=0u64; let mut ctl_k0=0u64; let mut ctl_ku=0u64; let mut pow_star=0u64; let mut pow_k0=0u64; let mut pow_ku=0u64;
    let mut tries=0u64;
    while cases < 400_000 && tries < 200_000_000 { tries+=1;
        let kk=rng.range(1,6) as u128; let mm=kk+1; let g=kk+2; let m=rng.range(1,3) as u128; let aa=rng.range(1,60) as u128;
        let q=rng.range(2,1000) as u128; let pmax=(2*q-1)/(mm*(mm+2)); if pmax<1 {continue}
        let p=rng.range(1,pmax as u64) as u128; if gcd(p,q)!=1 {continue}
        let q2=rng.range(2,1000) as u128; let p2max=(2*q2-1)/(mm*(mm+2)); if p2max<1 {continue}
        let p2=rng.range(1,p2max as u64) as u128; if gcd(p2,q2)!=1 {continue}
        // eps' = p2/q2 >= eps = p/q  and eps' < g*eps (lambda in [1,g)); (E) already holds for both
        if !(p2*q >= p*q2) {continue}
        if !(p2*q < g*p*q2) {continue}
        let d = g*p*q2 - p2*q; // >0
        // R0 = 2 m p2 q / d ; S = ceil(g R0) + m
        let s = cdiv(2*g*m*p2*q, d) + m; if s>16 {continue}
        let mut fs=1u128; for i in 1..=s {fs*=i}
        let kappa = 2*kk*(kk+1)*(kk+2)*fs;
        let t = aa+q;
        cases+=1;
        // k_* : least k>=1 with g^k >= R0 eps M T kappa = 2 m p p2 M T kappa / d  <=> g^k d >= 2 m p p2 M T kappa
        let rhs = cm!(cm!(cm!(cm!(cm!(2,m),p),p2),mm),cm!(t,kappa));
        let mut ks=1u32; loop { let mut gp=1u128; for _ in 0..ks {gp=cm!(gp,g);} if cm!(gp,d) >= rhs {break} ks+=1; }
        let ystar = cdiv(rhs,d); let ks_cl = clog(g,ystar).max(1);
        if ks!=ks_cl { bad+=1; eprintln!("BAD k* {:?}",(kk,m,aa,p,q,p2,q2)); }
        if is_pow(g,ystar) && rhs%d==0 { pow_star+=1 }
        if clog(g,ystar)!=ks_cl { ctl_star+=1 } // (max(1,.) control: without the max the closed form differs)
        // k_u: least k with eps'/g^k <= 1/(2MT)  <=> 2 M T p2 <= q2 g^k
        let nu_=cm!(cm!(cm!(2,mm),t),p2);
        let mut ku=0u32; loop { let mut gp=1u128; for _ in 0..ku {gp=cm!(gp,g);} if cm!(q2,gp)>=nu_ {break} ku+=1; }
        let yu=cdiv(nu_,q2); if ku!=clog(g,yu) { bad+=1; eprintln!("BAD gap k_u"); }
        if nu_%q2==0 && is_pow(g,yu) {pow_ku+=1}
        if ilog(g,yu)!=ku {ctl_ku+=1}
        // k_0: least k with eps'/g^k < mu, mu=min(1/(6M(M+1)T),(g-lambda)/(4 K M^2)):
        //   (a) 6M(M+1)T p2 < q2 g^k   (b) 4 K M^2 p p2 < d g^k
        let a_=cm!(cm!(cm!(6,mm),mm+1),cm!(t,p2)); let b_=cm!(cm!(cm!(4,kk),cm!(mm,mm)),cm!(p,p2));
        let mut k0=0u32; loop { let mut gp=1u128; for _ in 0..k0 {gp=cm!(gp,g);} if a_ < cm!(q2,gp) && b_ < cm!(d,gp) {break} k0+=1; }
        let f1=a_/q2; let f2=b_/d; let y0=f1.max(f2);
        if k0!=clog(g,y0+1) { bad+=1; eprintln!("BAD gap k_0"); }
        if is_pow(g,y0) {pow_k0+=1}
        if y0>=1 && clog(g,y0)!=clog(g,y0+1) {ctl_k0+=1}
        // closed-form of floor(eps'/mu) = max of the two floors (checked here)
    }
    println!("RESULT gap depths: cases={} bad={} ; boundary: k* exact={}, k_u exact={}, Y0 exact power={} ; controls differ: k*(no max1)={}, k_u(log)={}, k_0(no +1)={}", cases,bad,pow_star,pow_ku,pow_k0,ctl_star,ctl_ku,ctl_k0);
}
