// own code. Exact integer (u64/u128/i128, overflow checks on). No floats in claims.
use std::env;
fn gcd(a:u64,b:u64)->u64{ if b==0{a}else{gcd(b,a%b)} }
fn is_prime(n:u64)->bool{ if n<2{return false;} let mut d=2; while d*d<=n{ if n%d==0{return false;} d+=1;} true }
fn next_prime(mut n:u64)->u64{ while !is_prime(n){n+=1;} n }
fn phi(n:u64)->u64{ (1..=n).filter(|&k| gcd(k,n)==1).count() as u64 }
fn invmod(a:u64,m:u64)->u64{ // a coprime to m prime
  let (mut r0,mut r1)=(m as i128,(a%m) as i128); let (mut s0,mut s1)=(0i128,1i128);
  while r1!=0{ let q=r0/r1; let t=r0-q*r1; r0=r1; r1=t; let t=s0-q*s1; s0=s1; s1=t; }
  assert!(r0==1); (((s0%(m as i128))+(m as i128))%(m as i128)) as u64 }
fn lres(n:u64,h:u64)->u64{ let r=n%h; r.min(h-r) }

// mode ns C M h K Z variant   variant: full | k0 | quarter | kminus1 | old
fn ns(args:&[String]){
  let c:u64=args[0].parse().unwrap(); let m:u64=args[1].parse().unwrap(); let h:u64=args[2].parse().unwrap();
  let k:u64=args[3].parse().unwrap(); let z:u64=args[4].parse().unwrap(); let var=args[5].as_str();
  assert!(is_prime(h));
  let lo=(h+m-1)/m; let hi= if var=="quarter"{h/4}else{h/2};
  let kmax:u64= match var{"k0"=>0,"kminus1"=>2*c-3,_=>2*c-2};
  let (mut states,mut surv,mut nonnat,mut crit_mis,mut maxbz,mut below_kc_dead)=(0u64,0u64,0u64,0u64,0u64,0u64);
  let mut expected:u64=0;
  let mut ex_bad=0u64;
  for b in 1..=(2*c-1){
    let bh=b*h;
    for a in 0..bh{
      if gcd(a,b)!=1{continue;}
      states+=1;
      // direct definition
      let mut surv_d=true;
      'o: for kk in 0..=kmax{ for cp in lo..=hi{
        let u=(kk*h+cp) as u128; let r=((u*(a as u128))%(bh as u128)) as u64; let d=r.min(bh-r);
        if (d as u128)*(k as u128)*(c as u128)*(m as u128) < bh as u128 { surv_d=false; break 'o; }
      }}
      // criterion of survexact (independent of the above), only meaningful for full variant
      let ah=a%h; let mut surv_c=false; let mut zz=0;
      if ah!=0 { let iv=invmod(ah,h); zz=iv.min(h-iv); surv_c=true;
        let mut y=1u64; while y*k*c*m < bh { if lres(y*zz,h) >= lo { surv_c=false; break; } y+=1; } }
      if var=="full" && surv_c!=surv_d { crit_mis+=1; }
      if var=="full" && ah!=0 && b*zz<=k*c && !surv_d { below_kc_dead+=1; }
      if surv_d{
        surv+=1;
        // natural: exists z1>=1, b z1<=Z, z1 a == +-1 mod h  (brute)
        let mut nat=false; let mut z1=1; while b*z1<=z { let p=(z1*(ah))%h; if p==1||p==h-1{nat=true;break;} z1+=1; }
        if !nat{nonnat+=1;}
        if ah!=0 { maxbz=maxbz.max(b*zz); }
      }
    }
  }
  // expected survivor count formula 2 sum phi(b) floor(2C/b)  (claim; K=2 M=64)
  for b in 1..=(2*c-1){ expected+=2*phi(b)*((2*c)/b); }
  if surv!=expected{ ex_bad=1; }
  println!("NS C={} M={} h={} (h/CM={:.2}) K={} Z={} var={} states={} surv={} NONNATURAL={} maxbz(surv)={} (2C={}) formula2sum={} formula_match={} crit_mismatch={} dead_with_bz<=KC={}",
    c,m,h,h as f64/((c*m) as f64),k,z,var,states,surv,nonnat,maxbz,2*c,expected,ex_bad==0,crit_mis,below_kc_dead);
}

// collapse exhaustive: min_k dist(k a/b + m/Q) == dist(b m/Q)/b, a coprime to b. Integer form over denominator bQ.
fn collapse(args:&[String]){
  let bmax:u64=args[0].parse().unwrap(); let qmax:u64=args[1].parse().unwrap();
  let (mut tests,mut bad,mut ctl_diff)=(0u64,0u64,0u64);
  for b in 1..=bmax{ for q in 1..=qmax{ for a in 0..b{
    let cop=gcd(a,b)==1; if !cop && b>1 {
      // control: non-coprime a: collapse should fail for some m
      let mut fails=false;
      for mm in 0..q{ let bq=b*q; let mut mn=u64::MAX;
        for k in 0..b{ let r=(k*a*q+mm*b)%bq; mn=mn.min(r.min(bq-r)); }
        let rr=(mm*b)%q; let dq=rr.min(q-rr); if mn!=dq {fails=true;break;} }
      if fails{ctl_diff+=1;} continue; }
    if !cop {continue;}
    for mm in 0..q{ let bq=b*q; let mut mn=u64::MAX;
      for k in 0..b{ let r=(k*a*q+mm*b)%bq; mn=mn.min(r.min(bq-r)); }
      let rr=(mm*b)%q; let dq=rr.min(q-rr); tests+=1; if mn!=dq{bad+=1;} }
  }}}
  println!("COLLAPSE b<={} Q<={} coprime tests={} violations={} ; non-coprime (b,a,Q) triples where identity fails={}",bmax,qmax,tests,bad,ctl_diff);
}

// sizes: C M hmult nu m
fn sizes(args:&[String]){
  let c:u128=args[0].parse().unwrap(); let m:u128=args[1].parse().unwrap(); let hm:u128=args[2].parse().unwrap();
  let nu:u64=args[3].parse().unwrap(); let mc:u128=args[4].parse().unwrap();
  let z=4*c; let n=4*c*m;
  let h=next_prime((hm*c*m) as u64) as u128;
  let mut primes=vec![]; let mut p=z as u64+1; while (primes.len() as u64)<nu { p=next_prime(p); primes.push(p as u128); p+=1; }
  let sump:u128=primes.iter().map(|&p|p-3).sum();
  let clock=n-n/m; let refc=(2*c-1)*(h/2-(h+m-1)/m+1); let v0=(2*c-1)*(nu as u128);
  let nn:u128=(1..=(2*c-1)).map(|b|z/b).sum();
  let vx=nn*(sump+mc); let tot=clock+refc+v0+vx;
  let e=nu as u128+mc;
  println!("SIZES C={} M={} h={} (h/CM={}) nu={} m={} E={} p_nu={} | clock={} ref={} (ref/C^2={:.1}) V0={} |Nat|={} unary={}*{} V_X={} (vx/C^2={:.1}) TOTAL={} ; logC/log|V|={:.4}",
    c,m,h,h/(c*m),nu,mc,e,primes.last().unwrap_or(&0),clock,refc,refc as f64/((c*c) as f64),v0,nn,nn,sump,vx,vx as f64/((c*c) as f64),tot,(c as f64).ln()/(tot as f64).ln());
}
fn main(){
  let a:Vec<String>=env::args().collect();
  match a[1].as_str(){ "ns"=>ns(&a[2..]), "collapse"=>collapse(&a[2..]), "sizes"=>sizes(&a[2..]), _=>panic!() }
}
