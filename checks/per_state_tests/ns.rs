// own test of Hypothesis NS (the earlier run). usage: ns C M h K [maxprint]
// level = 1/(K*C*M). exact integers (u64/i64, overflow-checks on). no floats.
use std::env;
fn gcd(a:u64,b:u64)->u64{ if b==0{a}else{gcd(b,a%b)} }
fn inv(a:u64,m:u64)->u64{ // modular inverse, m>1, gcd=1
    let (mut r0,mut r1)=(m as i64,(a%m) as i64); let (mut t0,mut t1)=(0i64,1i64);
    while r1!=0{ let q=r0/r1; let r2=r0-q*r1; r0=r1; r1=r2; let t2=t0-q*t1; t0=t1; t1=t2; }
    assert!(r0==1,"not invertible");
    (((t0%(m as i64))+(m as i64))%(m as i64)) as u64
}
fn is_prime(n:u64)->bool{ if n<2{return false} let mut d=2; while d*d<=n{ if n%d==0{return false} d+=1;} true }
// direct test: does state (b,a) get killed by family bp ? returns true if some coefficient has dist<level
fn killed_direct(b:u64,a:u64,bp:u64,h:u64,c_:u64,m:u64,k:u64)->bool{
    let bb=b*h; let lo=(h+m-1)/m; let hi=(h-1)/2; let ib=inv(bp,h);
    for cp in lo..=hi{ let c=(ib*cp)%h; let u=bp*c; let r=(u*a)%bb; let d=r.min(bb-r); if d*k*c_*m<bb {return true;} }
    false
}
// incremental: returns true if killed
fn killed_inc(b:u64,a:u64,bp:u64,h:u64,c_:u64,m:u64,k:u64,ib:u64)->bool{
    let bb=(b*h) as i64; let lo=(h+m-1)/m; let hi=(h-1)/2;
    let mut c=(ib*lo)%h; let u=bp*c; let mut r=((u%(bb as u64))*a%(bb as u64)) as i64;
    let s1=(((bp*ib)%(bb as u64))*a%(bb as u64)) as i64;
    let s2=(((bp*h)%(bb as u64))*a%(bb as u64)) as i64;
    let thr=bb as u64; let kk=k*c_*m;
    let mut cp=lo;
    loop{
        let d=(r.min(bb-r)) as u64;
        if d*kk<thr {return true;}
        if cp==hi {break;}
        cp+=1; c+=ib; r+=s1; if c>=h {c-=h; r-=s2;}
        r%=bb; if r<0 {r+=bb;}
    }
    false
}
fn main(){
    let a:Vec<String>=env::args().collect();
    let c_:u64=a[1].parse().unwrap(); let m:u64=a[2].parse().unwrap(); let h:u64=a[3].parse().unwrap(); let k:u64=a[4].parse().unwrap();
    let maxprint:usize=if a.len()>5{a[5].parse().unwrap()}else{20};
    let z=4*c_;
    assert!(is_prime(h),"h not prime");
    let nb=2*c_-1;
    let ibs:Vec<u64>=(0..=nb).map(|bp| if bp==0{0}else{inv(bp,h)}).collect();
    let (mut tot_nat_all,mut tot_unnat_all,mut tot_unnat_own,mut tot_nat_own)=(0u64,0u64,0u64,0u64);
    let mut zero_states=0u64; let mut zero_surv_own=0u64;
    let mut cex:Vec<(u64,u64)>=vec![];
    let mut killer_hist=vec![0u64;(nb+1) as usize];
    let mut states=0u64; let mut selfchk=0u64; let (mut pred,mut alive_n,mut alive_pred,mut maxz0)=(0u64,0u64,0u64,0u64);
    for b in 1..=nb{
        // natural residues mod h
        let mut nat=vec![false;h as usize];
        let mut z1=1; while b*z1<=z{ let i=inv(z1,h); nat[i as usize]=true; nat[((h-i)%h) as usize]=true; z1+=1; }
        let bb=b*h;
        for aa in 0..bb{
            if gcd(aa,b)!=1 {continue;}
            states+=1;
            let isnat=nat[(aa%h) as usize];
            let predicted= aa%h!=0 && { let i=inv(aa%h,h); b*i.min(h-i)<=k*c_ }; if predicted {pred+=1;}
            if aa%h==0 { zero_states+=1; }
            // own family first
            if killed_inc(b,aa,b,h,c_,m,k,ibs[b as usize]) { 
                if states%1013==0 { selfchk+=1; assert!(killed_direct(b,aa,b,h,c_,m,k)); }
                continue; }
            if states%1013==0 { selfchk+=1; assert!(!killed_direct(b,aa,b,h,c_,m,k)); }
            if aa%h==0 { zero_surv_own+=1; }
            if isnat {tot_nat_own+=1} else {tot_unnat_own+=1}
            let mut alive=true;
            for bp in 1..=nb{ if bp==b {continue;}
                if killed_inc(b,aa,bp,h,c_,m,k,ibs[bp as usize]){ alive=false; if !isnat {killer_hist[bp as usize]+=1;} 
                    if states%1013==0 {selfchk+=1; assert!(killed_direct(b,aa,bp,h,c_,m,k));}
                    break; } }
            if alive{ alive_n+=1; if predicted{alive_pred+=1;} if aa%h!=0 { let i=inv(aa%h,h); let z0=b*i.min(h-i); if z0>maxz0{maxz0=z0;} } if isnat {tot_nat_all+=1} else {tot_unnat_all+=1; cex.push((b,aa));} }
        }
    }
    println!("RESULT C={} M={} h={} K={} Z={} states(gcd(a,b)=1)={} a0modh_states={} a0modh_surviving_own_family={}",c_,m,h,k,z,states,zero_states,zero_surv_own);
    println!("  own-family-only survivors: natural={} UNNATURAL={}",tot_nat_own,tot_unnat_own);
    println!("  all-family survivors:      natural={} UNNATURAL(counterexamples to NS)={}",tot_nat_all,tot_unnat_all);
    let kh:Vec<String>=(1..=nb).filter(|&i|killer_hist[i as usize]>0).map(|i|format!("b'={}:{}",i,killer_hist[i as usize])).collect();
    println!("  first killer (after own) of own-surviving unnatural states: {}",kh.join(" "));
    println!("  STRUCTURE: survivors={} ; predicted set {{b*z1min<=K*C}} size={} ; survivors inside predicted={} ; max b*z1min over survivors={} (K*C={}) ; exact equality survivors==predicted: {}",alive_n,pred,alive_pred,maxz0,k*c_,alive_n==pred&&alive_pred==pred);
    println!("  selfchecks vs direct: {}",selfchk);
    for (i,(b,aa)) in cex.iter().enumerate(){ if i>=maxprint{break;} println!("  COUNTEREXAMPLE b={} a={} a_mod_h={}",b,aa,aa%h); }
    if tot_unnat_all==0 {println!("  NS HOLDS at these parameters");} else {println!("  NS FAILS at these parameters");}
}
