// exact brute force of the earlier run Lemma refstep and Lemma offset1. overflow checks ON, integers only.
// usage: lem refstep C M h [Zfactor]     (Z=4C by default)
//        lem offset1 C M h p1,p2,.. [ysample]
use std::env;
fn gcd(a:u64,b:u64)->u64{ if b==0{a}else{gcd(b,a%b)} }
fn inv(a:u64,m:u64)->u64{ let(mut r0,mut r1)=(m as i128,(a%m) as i128); let(mut t0,mut t1)=(0i128,1i128);
  while r1!=0{let q=r0/r1;let r2=r0-q*r1;r0=r1;r1=r2;let t2=t0-q*t1;t0=t1;t1=t2;} assert!(r0==1,"inv"); (((t0%(m as i128))+(m as i128))%(m as i128)) as u64 }
fn is_prime(n:u64)->bool{ if n<2{return false} let mut d=2; while d*d<=n{ if n%d==0{return false} d+=1;} true }
fn refstep(c:u64,m:u64,h:u64,z:u64){
    // hypothesis of the lemma, exact: h/(M(Z+1)) + 1 < delta' h, delta'=1/(2CM)  <=>  2CM*h*(.. ) use rationals:
    // h/(M(Z+1)) + 1 < h/(2CM)  <=>  multiply by 2CM(Z+1): 2C h + 2CM(Z+1) < h (Z+1)
    let hyp = 2*c*h + 2*c*m*(z+1) < h*(z+1);
    let lo=(h+m-1)/m; let hi=h/2; // integers c' in [h/M,h/2]
    let mut surv=0u64; let mut bad=0u64; let mut max_z0=0u64; let mut worst:Vec<u64>=vec![];
    let mut nat=vec![false;h as usize]; // s = +-z0^{-1}, 1<=z0<=Z
    for z0 in 1..=z{ if z0>=h{break;} let i=inv(z0,h); nat[i as usize]=true; nat[(h-i) as usize]=true; }
    for s in 0..h{
        let mut ok=true;
        for cp in lo..=hi{ let r=(cp*s)%h; let d=r.min(h-r); if d*2*c*m<h {ok=false;break;} } // dist>=1/(2CM)
        if ok{ surv+=1; if !nat[s as usize]{bad+=1; if worst.len()<5{worst.push(s);}}
            // z0 of survivor
            if s!=0{ let i=inv(s,h); let z0=i.min(h-i); if z0>max_z0{max_z0=z0;} } }
    }
    println!("refstep C={} M={} h={} Z={} lemma-hypothesis-holds={} h>=8CM={} : survivors={} (all s mod h incl 0) NOT of form +-z0^-1,z0<=Z: {} {:?} max z0 among survivors={}",c,m,h,z,hyp,h>=8*c*m,surv,bad,worst,max_z0);
    if hyp && bad>0 {println!("  !!! LEMMA REFSTEP VIOLATED"); }
}
fn offset1(c:u64,m:u64,h:u64,primes:Vec<u64>,ysample:usize){
    let z=4*c; let q:u64=primes.iter().product(); let hq=h*q; let hinv=inv(h%q,q);
    assert!(is_prime(h)); for &p in &primes{assert!(is_prime(p)&&p>z);}
    let p1=*primes.iter().min().unwrap();
    // candidate y: units mod q, y != 1
    let mut ys:Vec<u64>=(2..q).filter(|&y|gcd(y,q)==1).collect();
    let total=ys.len();
    if ysample>0 && ys.len()>ysample{ let step=ys.len()/ysample; ys=ys.into_iter().step_by(step).collect(); }
    let words=((q+63)/64) as usize;
    let mut max_frac_num=0u64; let mut worst_union=(0u64,0u64,0u64); // (bad count, z0, ...)
    let mut perx_viol=0u64; let mut max_single=(0u64,0u64);
    let mut min_good_total=u64::MAX; let mut all_good_ok=true;
    for z0 in 1..=z{
        let mut sets:Vec<Vec<u64>>=Vec::with_capacity(ys.len()); let mut cnts:Vec<u64>=vec![];
        for &y in &ys{
            let mm=((y+q-1)%q)*hinv%q; let u=1+h*mm; assert!(u%h==1&&u%q==y%q);
            let mut bs=vec![0u64;words]; let mut cnt=0u64;
            for j in 1..=q{ let w=((z0*j)%hq)*u%hq; let d=w.min(hq-w); if m*d<hq { bs[((j-1)/64) as usize]|=1<<((j-1)%64); cnt+=1; } }
            // per-x bound of the proof: |B|/q <= 4/M + g/q, g=gcd(m_x,q) ; check |B|*M <= 4q + M*g
            let g=gcd(mm,q); if cnt*m>4*q+m*g { perx_viol+=1; }
            if cnt>max_single.0{max_single=(cnt,y);}
            cnts.push(cnt); sets.push(bs);
        }
        // greedy adversary: choose 7 sets maximizing union
        let mut un=vec![0u64;words]; let mut chosen=0;
        while chosen<7 && !sets.is_empty(){
            let mut best=(0u64,0usize);
            for (i,s) in sets.iter().enumerate(){ let mut add=0u64; for w in 0..words{ add+=(s[w]&!un[w]).count_ones() as u64; } if add>best.0||i==0&&best.0==0{ if add>=best.0{best=(add,i);} } }
            for w in 0..words{ un[w]|=sets[best.1][w]; } chosen+=1;
        }
        let ucount:u64=un.iter().map(|w|w.count_ones() as u64).sum();
        let good=q-ucount; if good<min_good_total{min_good_total=good;}
        if ucount*8>7*q {all_good_ok=false;}
        if ucount>worst_union.0{worst_union=(ucount,z0,0);}
        let _=max_frac_num;
    }
    println!("offset1 C={} M={} h={} q={} primes={:?} (h>=40CM:{}, M>=64:{}, p1={} >=16:{}) units y!=1: {} (sampled {}) :",c,m,h,q,primes,h>=40*c*m,m>=64,p1,p1>=16,total,ys.len());
    println!("  per-y bound |B|<=4q/M+g violated for {} (y,z0) pairs; largest single bad set {}/{} (y={}) -> bound 4/M+1/p1 = {:.4} vs actual {:.4}",perx_viol,max_single.0,q,max_single.1,4.0/(m as f64)+1.0/(p1 as f64),(max_single.0 as f64)/(q as f64));
    println!("  greedy 7-set adversary: max bad union {}/{} = {:.4} at z0={} ; min good j count over z0 = {} ; bad fraction <= 7/8 holds: {}",worst_union.0,q,(worst_union.0 as f64)/(q as f64),worst_union.1,min_good_total,all_good_ok);
    if min_good_total==0 {println!("  !!! GREEDY ADVERSARY LEAVES NO ADMISSIBLE j: LEMMA OFFSET1 STATEMENT FAILS (explicit D, r, z0 exist)");}
}
fn main(){
    let a:Vec<String>=env::args().collect();
    match a[1].as_str(){
        "refstep"=>{ let c=a[2].parse().unwrap(); let m=a[3].parse().unwrap(); let h=a[4].parse().unwrap(); let z=if a.len()>5{a[5].parse().unwrap()}else{4*c}; refstep(c,m,h,z); }
        "offset1"=>{ let c=a[2].parse().unwrap(); let m=a[3].parse().unwrap(); let h=a[4].parse().unwrap(); let ps:Vec<u64>=a[5].split(',').map(|x|x.parse().unwrap()).collect(); let ys=if a.len()>6{a[6].parse().unwrap()}else{0}; offset1(c,m,h,ps,ys); }
        _=>panic!()}
}
