// for each "unnatural class" (b, z0<=4C, b !| z0) and each lift rho in (Z/b)^x, which reference families kill it?
// a = state with a = b*z0^{-1} (mod h), a*h^{-1} = rho (mod b). usage: cert C M h K
use std::env; use std::collections::BTreeMap;
fn gcd(a:u64,b:u64)->u64{ if b==0{a}else{gcd(b,a%b)} }
fn inv(a:u64,m:u64)->u64{ let(mut r0,mut r1)=(m as i128,(a%m) as i128); let(mut t0,mut t1)=(0i128,1i128);
  while r1!=0{let q=r0/r1;let r2=r0-q*r1;r0=r1;r1=r2;let t2=t0-q*t1;t0=t1;t1=t2;} assert!(r0==1); (((t0%(m as i128))+(m as i128))%(m as i128)) as u64 }
fn main(){
    let a:Vec<String>=env::args().collect();
    let c:u64=a[1].parse().unwrap(); let m:u64=a[2].parse().unwrap(); let h:u64=a[3].parse().unwrap(); let k:u64=a[4].parse().unwrap();
    let nb=2*c-1; let z=4*c; let lo=(h+m-1)/m; let hi=(h-1)/2;
    // returns first killing c' for family bp at state (b,aa), or 0
    let kill=|b:u64,aa:u64,bp:u64|->u64{ let bb=b*h; let ib=inv(bp,h);
        for cp in lo..=hi{ let cc=(ib*cp)%h; let u=bp*cc; let r=(u*aa)%bb; let d=r.min(bb-r); if d*k*c*m<bb {return cp;} } 0 };
    let mut univ_hist:BTreeMap<u64,u64>=BTreeMap::new(); let mut none_univ=vec![]; let mut unkilled=0u64; let mut classes=0u64;
    let mut small_z0_classes=0u64; let mut worst_r=0.0f64; let mut worst=(0u64,0u64,0u64,0u64,0u64); let mut ratios:Vec<(u64,u64,u64,f64)>=vec![]; let mut max_cp_ratio=0.0f64;
    for b in 1..=nb{ for z0 in 1..=z{ if z0%b==0 || z0>=h {continue;} classes+=1;
        let sigma=inv(z0,h); let a_h=(b*sigma)%h;
        let rhos:Vec<u64>=(1..=b).filter(|&r|gcd(r,b)==1||b==1).collect();
        let mut killcount=vec![0u64;(nb+1) as usize]; let mut nrho=0;
        for &rho in &rhos{ nrho+=1;
            // a mod bh: a = a_h mod h, a = rho*h mod b
            let mut aa=0; for t in 0..b{ let cand=a_h+t*h; if (cand%b)==((rho*h)%b) {aa=cand;break;} } 
            let mut any=false; let mut best_cp=u64::MAX; let mut best_bp=0;
            for bp in 1..=nb{ let cp=kill(b,aa,bp); if cp>0{ killcount[bp as usize]+=1; any=true; if cp<best_cp{best_cp=cp;best_bp=bp;} let ratio=(cp as f64)/(h as f64)*(m as f64); if ratio>max_cp_ratio{max_cp_ratio=ratio;} } }
            if !any {unkilled+=1;} else { let r=(best_cp as f64)/(h as f64)*(m as f64); if r>worst_r {worst_r=r; worst=(b,z0,rho,best_bp,best_cp);} }
        }
        if z0<=2*c {small_z0_classes+=1;}
        let univ:Vec<u64>=(1..=nb).filter(|&bp|killcount[bp as usize]==nrho).collect();
        if let Some(&f)=univ.first(){ *univ_hist.entry(f).or_insert(0)+=1; if f>1 { println!("    EXC b={} z0={} universal killers b'={:?} (b'=1 does not kill all rho)",b,z0,univ); } } else { none_univ.push((b,z0,killcount.clone())); }
    } }
    println!("cert C={} M={} h={} K={}: classes(b,z0<=4C,b!|z0)={} (of which z0<=2C: {}); (class,rho) pairs killed by NO family: {}",c,m,h,k,classes,small_z0_classes,unkilled);
    println!("  smallest UNIVERSAL killing family b' (kills every rho of the class): histogram {:?}",univ_hist);
    println!("  classes with no universal killer (need different b' for different rho): {}",none_univ.len());
    for (b,z0,kc) in none_univ.iter().take(6){ println!("    b={} z0={} kill counts per b'(1..): {:?}",b,z0,&kc[1..]); }
    println!("  WORST (class,rho): minimal killing c' over ALL families is largest: b={} z0={} rho={} family b'={} c'={} = {:.4} h  (= {:.3}*h/M)",worst.0,worst.1,worst.2,worst.3,worst.4,(worst.4 as f64)/(h as f64),worst_r);
    println!("  max over kills of (smallest killing c')*M/h = {:.3}  (c' range is [1,M/2*...], i.e. c' up to {:.1}*h/M)",max_cp_ratio,(m as f64)/2.0);
}
