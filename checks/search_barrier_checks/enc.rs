// independent review checks own exact test of block-grouped encoding (Lemma block) end to end + size chain.
use std::collections::BTreeSet;
type U=u128;
fn gcd(a:U,b:U)->U{ if b==0 {a} else {gcd(b,a%b)} }
fn modinv(a:U,m:U)->U{ // a^-1 mod m, gcd=1
  let (mut r0,mut r1,mut s0,mut s1)=(m as i128,(a%m) as i128,0i128,1i128);
  while r1!=0{ let q=r0/r1; let t=r0-q*r1; r0=r1; r1=t; let t=s0-q*s1; s0=s1; s1=t; }
  assert_eq!(r0,1); (((s0%(m as i128))+(m as i128))%(m as i128)) as U }
fn is_prime(n:U)->bool{ if n<2 {return false;} let mut d=2; while d*d<=n { if n%d==0 {return false;} d+=1;} true }
struct Rng(u64);
impl Rng{ fn next(&mut self)->u64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; self.0 } fn r(&mut self,m:u64)->u64{ self.next()%m } }
type Clause=Vec<(usize,bool)>; // (var, negated)
struct Sys{ h:U, ps:Vec<U>, z:Vec<U>, x:Vec<(U,U)> }
fn crt(res:&[(U,U)])->(U,U){ // (r,q) with r = res_i mod p_i, q=prod
  let q:U=res.iter().map(|x|x.1).product(); let mut r=0; for &(a,p) in res { let m=q/p; r=(r+a*m%q*modinv(m,p))%q; } (r,q) }
fn build(nv:usize,blocks:&Vec<Vec<usize>>,ps:&Vec<U>,h:U,phi:&Vec<Clause>,mode:u32)->Sys{
  // mode 0 correct; 1 omit pairs (i); 2 flip: use assignments making every literal TRUE
  let mut z=ps.clone(); let mut x=vec![];
  if mode!=1 { for (i,bl) in blocks.iter().enumerate(){ for r in ((1u128<<bl.len())+1)..ps[i] { x.push((r,ps[i])); } } }
  let _=nv;
  for (ci,cl) in phi.iter().enumerate(){ if mode==2 && ci==0 {continue;}
    let mut tb:Vec<usize>=cl.iter().map(|&(v,_)| blocks.iter().position(|b|b.contains(&v)).unwrap()).collect(); tb.sort(); tb.dedup();
    let tot:usize=tb.iter().map(|&i|blocks[i].len()).sum();
    for mask in 0u32..(1<<tot){
      // assign
      let mut asg=std::collections::HashMap::new(); let mut pos=0; let mut res=vec![];
      for &i in &tb { let mut rho:U=1; for (u,&var) in blocks[i].iter().enumerate(){ let bit=(mask>>(pos+u))&1; asg.insert(var,bit==1); if bit==1 {rho+=1<<u;} } pos+=blocks[i].len(); res.push((rho,ps[i])); }
      let lit_true=|&(v,neg):&(usize,bool)| asg[&v]!=neg;
      let ok= cl.iter().all(|l|!lit_true(l));
      if ok { let (r,q)=crt(&res); x.push((r,q)); } }
  }
  z.sort(); Sys{h,ps:ps.clone(),z,x}
}
fn is_sol(s:&Sys,x:U)->bool{ s.z.iter().all(|&p|x%p!=0) && s.x.iter().all(|&(r,q)|x%q!=r) }
fn speeds(s:&Sys)->(Vec<U>,U,U,U){ // V0 sorted dedup, M, L, ML
  let h=s.h; let m=h-1; let k=h-2; let l=h*s.ps.iter().product::<U>(); let ml=m*l;
  let mut v:Vec<U>=(1..=k).map(|j|j*l).collect();
  for b in 2..h { if 2*b<h && gcd(b,h)==1 { v.push(b*ml/h); } }
  for l2 in 2..h { if h%l2==0 && is_prime(l2) { v.push(ml/l2); } }
  for &p in &s.z { v.push(ml/p); }
  for &(r,q) in &s.x { // c ≡1 mod h, c*r ≡1 mod q
    let cinv=modinv(r%q,q); let (c,_)=crt(&[(1,h),(cinv,q)]); let _=c;
    // crt() uses modinv on m=q'/p with p; works since h,q coprime
    v.push(c*ml/(h*q)); }
  v.sort(); v.dedup(); (v,m,l,ml)
}
// decision ML(V)>=p/q via candidates (s+p/q)/w
fn decide(v:&[U],p:U,q:U)->bool{
  for &w in v { let den=q*w; for s in 0..w { let t=s*q+p; if v.iter().all(|&u|{ let x=(t*u)%den; x.min(den-x)>=p*w }) {return true;} } } false }
fn main(){
 let mut rng=Rng(0xD067_0001);
 // ---- prime supply exact for b<=26
 { let lim:usize=1<<28; let mut sieve=vec![true;lim/2+1]; // odd only: index i -> 2i+1
   let mut i=1; while (2*i+1)*(2*i+1)<=lim { if sieve[i] { let p=2*i+1; let mut j=(p*p-1)/2; while j<sieve.len(){ sieve[j]=false; j+=p; } } i+=1; }
   let cnt=|a:usize,b:usize|->usize{ // primes in (a,b], a,b>=2
      let mut c=0; if a<2 && b>=2 {c+=1;} let mut x=a.max(2)+1; if x%2==0 {x+=1;} while x<=b { if sieve[(x-1)/2] {c+=1;} x+=2;} c+ if a<2 {0} else if a<2 {0} else {0} };
   let mut ok=true; for b in 2..=26usize { let c=cnt(1<<b,1<<(b+2)); let need=(1usize<<(b+1)); if c*b<need { ok=false; println!("P_b FAILS at b={} count={}",b,c);} }
   println!("prime supply P_b (count*b >= 2^(b+1)) for 2<=b<=26: {}",ok); }
 // ---- small end-to-end
 let blocks=vec![vec![0usize,1],vec![2,3]]; let ps=vec![5u128,7];
 let mut stats=[[0u32;4];3]; // per h: sat count, unsat count, solutions mismatch, ML mismatch
 let (mut ctrl1_wrong,mut ctrl1_unsat,mut ctrl2_wrong,mut ctrl2_tot)=(0,0,0,0);
 let (mut nsat,mut nuns)=(0,0);
 for it in 0..70{
   let m=1+rng.r(9) as usize; let mut phi:Vec<Clause>=vec![];
   while phi.len()<m { let w=1+rng.r(3) as usize; let mut vars:Vec<usize>=vec![]; while vars.len()<w { let v=rng.r(4) as usize; if !vars.contains(&v){vars.push(v);} }
      let cl:Clause=vars.iter().map(|&v|(v,rng.r(2)==1)).collect(); if !phi.contains(&cl){phi.push(cl);} }
   let sat=|a:u32|->bool{ phi.iter().all(|cl|cl.iter().any(|&(v,neg)| ((a>>v)&1==1)!=neg)) };
   let nsats=(0..16u32).filter(|&a|sat(a)).count();
   if nsats>0 {nsat+=1;} else {nuns+=1;}
   for (hi,&h) in [37u128,38].iter().enumerate(){
     let s=build(4,&blocks,&ps,h,&phi,0);
     assert!(s.x.iter().all(|&(r,q)| q>=2 && q<=h-2 && gcd(r,q)==1));
     let nsol=(0..35u128).filter(|&x|is_sol(&s,x)).count();
     // bijection: each satisfying assignment maps to a distinct solution
     let mut imgs=BTreeSet::new(); for a in 0..16u32{ let r1=1+(a&1)+2*((a>>1)&1); let r2=1+((a>>2)&1)+2*((a>>3)&1); let (x,_)=crt(&[(r1 as U,5),(r2 as U,7)]); assert_eq!(is_sol(&s,x),sat(a)); imgs.insert(x);} assert_eq!(imgs.len(),16);
     if nsol!=nsats {stats[hi][2]+=1;}
     let (v,m_,_l,_ml)=speeds(&s); let mm=m_;
     let yes=decide(&v,1,mm); let no_star=decide(&v,mm*mm-1,mm*mm*mm);
     if yes!=(nsats>0) || (no_star!=(nsats>0)) { stats[hi][3]+=1; println!("ML MISMATCH it={} h={} sat={} yes={} star={}",it,h,nsats,yes,no_star); }
     if nsats>0 {stats[hi][0]+=1} else {stats[hi][1]+=1}
     if hi==0 && it<40 { // controls
        let s1=build(4,&blocks,&ps,h,&phi,1); let (v1,m1,_,_)=speeds(&s1); let y1=decide(&v1,1,m1);
        if nsats==0 { ctrl1_unsat+=1; if y1 {ctrl1_wrong+=1;} }
        let s2=build(4,&blocks,&ps,h,&phi,2); let nsol2=(0..35u128).filter(|&x|is_sol(&s2,x)).count(); ctrl2_tot+=1; if nsol2!=nsats {ctrl2_wrong+=1;} }
   }
 }
 println!("small: formulas sat={} unsat={}; per h (37,38): [sat,unsat,solcount mismatches,ML mismatches] = {:?}",nsat,nuns,stats);
 println!("control (i)-pairs omitted: unsat formulas accepted at 1/M: {}/{} (expect >0)",ctrl1_wrong,ctrl1_unsat);
 println!("control first clause dropped: solution-count mismatches {}/{} (expect >0)",ctrl2_wrong,ctrl2_tot);
 // ---- padded full V for h=38, c=2: |V|=2M-1
 { let h=38u128; let mut done=0;
   for it in 0..12{ let m=2+rng.r(6) as usize; let mut phi:Vec<Clause>=vec![];
    while phi.len()<m { let w=1+rng.r(3) as usize; let mut vars=vec![]; while vars.len()<w { let v=rng.r(4) as usize; if !vars.contains(&v){vars.push(v);} }
      let cl:Clause=vars.iter().map(|&v|(v,rng.r(2)==1)).collect(); if !phi.contains(&cl){phi.push(cl);} }
    let nsats=(0..16u32).filter(|&a| phi.iter().all(|cl|cl.iter().any(|&(v,neg)| ((a>>v)&1==1)!=neg))).count();
    let s=build(4,&blocks,&ps,h,&phi,0); let (mut v,mm,l,_)=speeds(&s); let target=(2*mm-1) as usize;
    if v.len()>target { println!("padding infeasible: |V0|={} > {}",v.len(),target); continue; }
    let mut j=mm+1; while v.len()<target { if j%mm!=0 { v.push(j*l); } j+=1; }
    v.sort(); v.dedup(); assert_eq!(v.len(),target);
    let yes=decide(&v,1,mm); let no_star=decide(&v,mm*mm-1,mm*mm*mm);
    assert_eq!(yes,nsats>0); assert_eq!(no_star,nsats>0); done+=1; let _=it; }
   println!("padded (c=2,h=38,|V|=2M-1=73): {} formulas, ML decisions agree with satisfiability",done); }
 // ---- size chain with real construction, c=2 (P=2, c2=1)
 for &(nu,k,m) in &[(16usize,3usize,20usize),(32,3,20)]{
   let b=(usize::BITS-(nu-1).leading_zeros()) as usize; // ceil log2 nu
   let beta=(nu+b-1)/b; let e0:U=(beta as U)*(1u128<<(b+2))+(m as U)*(1u128<<((b-1)*k));
   let mut h:U=(1u128<<((b+2)*k))+2; if h%2==1 {h+=1;}
   let bitlen=|x:U|->U{ 128-x.leading_zeros() as U };
   while !(e0+bitlen(h)+2<=(h-1)/2) { h+=2; }
   // primes
   let mut ps:Vec<U>=vec![]; let mut p:U=(1u128<<b)+1; while ps.len()<beta { if is_prime(p) && h%p!=0 {ps.push(p);} p+=1; }
   let pb=*ps.last().unwrap(); assert!(pb<=(1u128<<(b+2))); let pk=pb.pow(k as u32); 
   println!("nu={} k={} b={} beta={} E0={} h={} (2^((b+2)k)+2={}) p_beta={} p_beta^k<=h-2: {}  supply cond b+log2h<=2^b: {}",nu,k,b,beta,e0,h,(1u128<<((b+2)*k))+2,pb,pk<=h-2, (b as U)+bitlen(h)<=(1u128<<b));
   // blocks
   let mut blocks:Vec<Vec<usize>>=vec![]; for i in 0..beta { blocks.push(((i*b)..((i+1)*b).min(nu)).collect()); }
   // random k-clauses
   let mut phi:Vec<Clause>=vec![]; while phi.len()<m { let mut vars=vec![]; while vars.len()<k { let v=rng.r(nu as u64) as usize; if !vars.contains(&v){vars.push(v);} } let cl:Clause=vars.iter().map(|&v|(v,rng.r(2)==1)).collect(); if !phi.contains(&cl){phi.push(cl);} }
   let s=build(nu,&blocks,&ps,h,&phi,0);
   let e=(s.z.len()+s.x.len()) as U; assert!(e<=e0,"E>E0");
   let sumdiff:U=(0..beta).map(|i| ps[i]-(1u128<<blocks[i].len())).sum(); let bound=sumdiff+(m as U)*(1u128<<((b-1)*k));
   assert!(e<=bound);
   assert!(s.x.iter().all(|&(r,q)| q>=2 && q<=h-2 && gcd(r,q)==1));
   let (mut v,mm,l,_ml)=speeds(&s); let v0=v.len(); let target=(2*mm-1) as usize; assert!(v0<=target);
   let a=target-v0; let mut j=mm+1; while v.len()<target { if j%mm!=0 { v.push(j*l); } j+=1; } let j0=j-1;
   assert!(j0<=mm+2*(a as U) && j0<5*mm);
   v.sort(); v.dedup(); assert_eq!(v.len(),target);
   let maxv=*v.last().unwrap(); let prodp:U=ps.iter().product();
   assert!(maxv<5*h*h*prodp);
   println!("   |Z|+|X|={} <= E0 ok; |V0|={} |V|=2M-1={} n+1=cM ok; max V bits={} ; nu={} ; bound nu+2nu/b+2log2h+b+2+log2(5)={}",e,v0,target,bitlen(maxv),nu,(nu as U)+2*(nu as U)/(b as U)+2*bitlen(h)+(b as U)+2+3);
   assert!(bitlen(maxv)>= nu as U);
 }
}
