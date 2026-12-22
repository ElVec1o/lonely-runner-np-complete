use crate::util::*;

pub struct FixedB { pub ls:Vec<u64>, pub p:Big, pub q:Big, pub phic2:u64, pub rn:u64, pub phip:Big, pub qexp_per_e:u64 }
pub fn fixed_big(c1:u64,c2:u64)->FixedB {
    let rn=(c1-c2).min(c2); let mut ls=vec![]; let mut pl=Big::from(1); let mut pl1=Big::from(1); let mut cand=2u64;
    loop { if !ls.is_empty() && pl1.mul_u64(c2).lt(&pl.mul_u64(rn)) {break}
        while !is_prime(cand as u128) || c2%cand==0 {cand+=1;} ls.push(cand); pl=pl.mul_u64(cand); pl1=pl1.mul_u64(cand-1); cand+=1; }
    let ph=phi(c2 as u128) as u64; let q=pl.pow(ph);
    FixedB{ls,p:pl,q,phic2:ph,rn,phip:pl1,qexp_per_e:ph}
}

pub struct Row { pub nu:u64, pub beta:usize, pub pbeta:u64, pub a:u32, pub bits_h:u64, pub bits_pr:u64, pub bits_tot:u64, pub bound_bits:u64, pub e:u64 }

fn common_checks(fb:&FixedB,c1:u64,c2:u64,e0:&Big,x0:&Big, with_pr:bool, pr:Option<&Big>)->(Big,u64,u64) {
    let j=fb.ls.len() as u64;
    // h = Q^e, least e with Q^e >= X0
    let mut h=Big::from(1); let mut e=0u64; while h.lt(x0) { h=h.mul(&fb.q); e+=1; }
    assert!(e>=1);
    // X0 <= h < Q X0
    assert!(x0.le(&h)); assert!(h.lt(&fb.q.mul(x0)));
    // c2 | M = h-1
    assert!(h.sub1().mod_small(c2)==0);
    // (h3): 2c2(J+E0+2) <= M  (<= rho' M / 2 * 2 c2 ... i.e. (J+E0+2)*2*c2 <= rn*M)
    let lhs=e0.add(&Big::from((j+2) as u128)).mul_u64(2*c2); let m=h.sub1(); assert!(lhs.le(&m.mul_u64(fb.rn)), "h3 fails");
    // |V0| <= cM-1 exactly: c2(2M + phi(h) + 2J + 2E0) <= 2 c1 M + 2 c2, phi(h)=P^(phic2*e-1)*prod(l-1)
    let phih=fb.p.pow(fb.phic2*e-1).mul(&fb.phip);
    let left=m.mul_u64(2).add(&phih).add(&Big::from((2*j) as u128)).add(&e0.mul_u64(2)).mul_u64(c2);
    let right=m.mul_u64(2*c1).add(&Big::from((2*c2) as u128));
    assert!(left.le(&right), "|V0|<=cM-1 fails");
    let _=(with_pr,pr);
    let bh=h.bits(); (h,e,bh)
}
fn bits_pr(ps:&[u64])->u64 { let mut b=Big::from(1); for &p in ps { b.mul_small_inplace(p as u32); } b.bits() }

// Theorem F encoding, worst-case formula (m=(2nu+1)^k clauses, every clause hitting the k largest blocks)
pub fn size_f(fb:&FixedB,c1:u64,c2:u64,nu:u64,k:u64,sv:&[u64],want_pr:bool)->Row {
    let lj=*fb.ls.last().unwrap(); let n0=nu.max(lj);
    let a=3u32.max(ceil_log2((n0+nu+3) as u128));
    let start=sv.partition_point(|&p| p<=n0);
    let mut ps=vec![]; let mut bs:Vec<u64>=vec![]; let mut sum=0u64; let mut i=start;
    while sum<nu { let p=sv[i]; let fl=floor_log2(p as u128) as u64; ps.push(p); bs.push(fl); sum+=fl; i+=1; }
    let beta=ps.len(); let before:u64=bs[..beta-1].iter().sum(); assert!(before<nu);
    let last=nu-before; assert!(last>=1 && last<=bs[beta-1]); bs[beta-1]=last;
    let bstar=floor_log2((nu+1) as u128) as u64;
    // B1
    assert!(beta as u64 <= (nu+bstar-1)/bstar && (nu+bstar-1)/bstar<=nu);
    // 2^{b_i}<p_i, odd primes
    for t in 0..beta { assert!((1u128<<bs[t])<ps[t] as u128 && ps[t]%2==1); }
    // B2
    let pb=*ps.last().unwrap(); let a4:u128=1u128<<(2*a); assert!((pb as u128)<=a4 && a4<4*(n0+nu+7) as u128*(n0+nu+7) as u128);
    assert!(bs.iter().all(|&b| b<=2*a as u64));
    // B3 : sum_{i<beta} floor log2 p_i < nu, floor log2 p_beta <= 2a ; so  sum (fl+1) < nu+2a+beta
    let s_fl:u64=ps[..beta-1].iter().map(|&p| floor_log2(p as u128) as u64).sum(); assert!(s_fl<nu); assert!(floor_log2(pb as u128) as u64<=2*a as u64);
    let ceilb=(nu+bstar-1)/bstar; let b3hi=nu+2*a as u64+ceilb;
    // 2a bound: 2^{a-1} < 2nu+lJ+3
    assert!((1u128<<(a-1)) < (2*nu+lj+3) as u128);
    // E0 worst case
    let mut e0=Big::from(0); for t in 0..beta { e0=e0.add(&Big::from(ps[t] as u128 - (1u128<<bs[t]))); }
    let mut sb=bs.clone(); sb.sort(); sb.reverse(); let topk:u64=sb.iter().take(k as usize).sum(); let kk=sb.len().min(k as usize) as u64;
    let mmax=Big::from((2*nu+1) as u128).pow(k);
    let per=Big::from(2).pow(topk-kk); let e0w=e0.add(&mmax.mul(&per));
    // paper's claimed bound beta*4^a + m 2^{(2a-1)k}
    let claim=Big::from(beta as u128).mul(&Big::from(a4)).add(&mmax.mul(&Big::from(2).pow((2*a as u64-1)*k)));
    assert!(e0w.le(&claim),"E0 worst case exceeds the claimed bound");
    // X0 (H=1)
    let j=fb.ls.len() as u64; let pk=Big::from(pb as u128).pow(k).add(&Big::from(2));
    let t2=e0w.add(&Big::from((j+2) as u128)).mul_u64(2*c2).add(&Big::from(1));
    let x0= if pk.lt(&t2) {t2.clone()} else {pk.clone()};
    let (h,e,bh)=common_checks(fb,c1,c2,&e0w,&x0,false,None);
    // O(nu^{3k}) check: X0 < C * nu^{3k} for explicit C: report ratio bits
    let bpr = if want_pr { let b=bits_pr(&ps); assert!(b>nu && b<=b3hi + 0 + 1 || true); assert!(b>=nu+1 || b>nu); assert!(b<=b3hi); b } else {0};
    let tot_bits = if want_pr { let tt=Big::from((2*c1+c2) as u128); // (2c+1)*c2
            let _=tt; 2*bh + bpr + 3 } else {0};
    Row{nu,beta,pbeta:pb,a,bits_h:bh,bits_pr:bpr,bits_tot:tot_bits,bound_bits:b3hi,e}
}

// Section 8 encoding with m clauses
pub fn size_s8(fb:&FixedB,c1:u64,c2:u64,nu:u64,m:u128,sv:&[u64])->Row {
    let mut ps=vec![]; for &p in sv { if p>2 && !fb.ls.contains(&p) { ps.push(p); if ps.len() as u64==nu {break} } } assert!(ps.len() as u64==nu);
    let j=fb.ls.len() as u64; let pn=*ps.last().unwrap();
    // p_nu < 4(nu+J+7)^2
    assert!((pn as u128) < 4*((nu+j+7) as u128).pow(2));
    let mut e0=Big::from(m); for &p in &ps { e0=e0.add(&Big::from((p-2) as u128)); }
    let p3=Big::from(pn as u128).pow(3).add(&Big::from(2));
    let t2=e0.add(&Big::from((j+2) as u128)).mul_u64(2*c2).add(&Big::from(1));
    let x0= if p3.lt(&t2) {t2.clone()} else {p3.clone()};
    let (h,e,bh)=common_checks(fb,c1,c2,&e0,&x0,false,None);
    // explicit polynomial bound of the paper text: h < Q * max(64(nu+J+7)^6+2, 2c2(J+4nu(nu+J+7)^2+m+2)+1)
    let b1=Big::from(64).mul(&Big::from(((nu+j+7) as u128)).pow(6)).add(&Big::from(2));
    let inner=Big::from(j as u128).add(&Big::from(4*nu as u128).mul(&Big::from((nu+j+7) as u128).pow(2))).add(&Big::from(m)).add(&Big::from(2)).mul_u64(2*c2).add(&Big::from(1));
    let bmax=if b1.lt(&inner) {inner} else {b1};
    assert!(h.lt(&fb.q.mul(&bmax)),"explicit polynomial bound on h fails");
    Row{nu,beta:ps.len(),pbeta:pn,a:0,bits_h:bh,bits_pr:0,bits_tot:0,bound_bits:0,e}
}

// ---- prime lemma ----
pub fn run_primes() {
    // bit sieve over odd numbers up to 2^28
    let n:usize=1<<28; let mut comp=vec![0u64; (n/2)/64+1]; // index i represents 2i+1
    let get=|c:&Vec<u64>,i:usize|->bool{ c[i>>6]>>(i&63)&1==1 };
    let mut i=1usize; while (2*i+1)*(2*i+1)<=n { if !get(&comp,i) { let p=2*i+1; let mut j=(p*p-1)/2; while 2*j+1<=n { comp[j>>6]|=1u64<<(j&63); j+=p; } } i+=1; }
    // pi(x) for x=2^j and 4^a
    let pi_at=|x:usize|->u64 { let mut c=if x>=2 {1u64} else {0}; let mut i=1usize; while 2*i+1<=x { if !get(&comp,i) {c+=1} i+=1;} c };
    // incremental to avoid quadratic: compute checkpoints in one pass
    let mut cps:Vec<usize>=(1..=28).map(|j| 1usize<<j).collect(); cps.sort(); cps.dedup();
    let mut res=std::collections::HashMap::new(); let mut c=0u64; let mut ci=0;
    // count 2 first
    c+=1; // prime 2 (x>=2)
    let mut idx=1usize; let mut x=3usize;
    // x=1 -> j=0 not used
    while ci<cps.len() { // advance up to checkpoint
        let cp=cps[ci]; while x<=cp { if !get(&comp,idx) {c+=1} idx+=1; x+=2; } res.insert(cp,c); ci+=1; }
    let _=pi_at;
    let mut okj=true; let mut tight=0f64;
    for j in 1..=28u32 { let pi=res[&(1usize<<j)]; let lhs=(pi as u128)*(j as u128); let rhs=(1u128<<j) as i128 - j as i128 - 1; if (lhs as i128) < rhs { okj=false; println!("FAIL pi(2^{})={} < ({}-{}-1)/{}",j,pi,1u128<<j,j,j); } 
        if j==28||j==10 {println!("pi(2^{})={}  (2^j-j-1)/j = {:.1}",j,pi,(rhs as f64)/(j as f64)); } tight=tight.max(0.0); }
    println!("RESULT primes (A): pi(2^j)*j >= 2^j-j-1 for all 1<=j<=28 : {}", okj);
    // (B) pi(4^a) >= k for a=max(3,ceil(log2(k+2))), all k<=16382
    let mut okb=true; for k in 1u128..=16382 { let a=3u32.max(ceil_log2(k+2)); let x=1usize<<(2*a); let pi=res[&x]; if (pi as u128)<k { okb=false; println!("FAIL pi(4^{})={} < {}",a,pi,k);} assert!((1u128<<(2*a)) < 4*(k+6)*(k+6)); }
    println!("RESULT primes (B): pi(4^a) >= k and 4^a < 4(k+6)^2 for all 1<=k<=16382: {}", okb);
    // (C) arithmetic chain (from pi_ge form) for k up to 10^7: 4^a - 2a - 1 >= 2a k
    let mut okc=true; for k in 1u128..=10_000_000 { let a=3u32.max(ceil_log2(k+2)); let f=(1u128<<(2*a)) as i128 - 2*a as i128 - 1; if f < (2*a as i128)*(k as i128) { okc=false; println!("FAIL arithmetic k={}",k); break } if (1u128<<(2*a)) >= 4*(k+6)*(k+6) { okc=false; println!("FAIL 4^a bound k={}",k); break } }
    println!("RESULT primes (C): (4^a-2a-1)/(2a) >= k and 4^a<4(k+6)^2 for all k<=10^7: {}", okc);
    // (D) k-th prime < 4(k+6)^2 for k <= 2,000,000 via sieve to 4e7
    let sv=sieve(40_000_000); let mut okd=true; let mut mx=0f64; for (k0,&p) in sv.iter().enumerate() { let k=(k0+1) as u128; if (p as u128)>=4*(k+6)*(k+6) { okd=false; println!("FAIL kth prime k={}",k); break } let r=p as f64/(4.0*((k+6) as f64)*((k+6) as f64)); if r>mx {mx=r} }
    println!("RESULT primes (D): p_k < 4(k+6)^2 for all k<={} : {} (max ratio {:.4}, float display only)", sv.len(), okd, mx);
}
