// independent review checks own exact test of the barrier proposition and corollary.
fn gcd(a:u128,b:u128)->u128{ if b==0 {a} else {gcd(b,a%b)} }
fn phi(n:u128)->u128{ (1..=n).filter(|&k|gcd(k,n)==1).count() as u128 }
struct Rng(u64);
impl Rng{ fn next(&mut self)->u64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; self.0 } fn r(&mut self,m:u64)->u64{ self.next()%m } }
// ||x/m|| < 1/M  <=>  min(x,m-x)*M < m   (x in 0..m)
fn near(x:u128,m:u128,mm:u128)->bool{ x.min(m-x)*mm<m }
fn umm(m:u128,mm:u128)->u128{ (0..m).filter(|&r|gcd(r,m)==1 && near(r,m,mm)).count() as u128 }
// decide: exists t with ||t v||>=1/M for all v (delta=p/q=1/M), candidates (s+delta)/v
fn decide(v:&[u128],mm:u128)->bool{
 // t=(s*M+1)/(M*w); t*v' = (sM+1)v'/(M w); dist >= 1/M  <=> min(x,Mw-x) >= w  where x=(sM+1)v' mod (Mw)
 for &w in v { for s in 0..w { let den=mm*w; let ok=v.iter().all(|&u|{ let x=((s*mm+1)*u)%den; x.min(den-x)>=w }); if ok {return true;} } } false
}
// sum of fractions exactly
fn addf(a:(u128,u128),b:(u128,u128))->(u128,u128){ let n=a.0*b.1+b.0*a.1; let d=a.1*b.1; let g=gcd(n,d).max(1); (n/g,d/g) }
fn main(){
 let mut rng=Rng(0x9E3779B97F4A7C15);
 let (mut inst,mut cnt_ok,mut hyp,mut hyp_good,mut hyp_ml,mut nothyp,mut nothyp_lt,mut cor_ok,mut cor_n)=(0,0,0,0,0,0,0,0,0);
 for it_ in 0..4000{ if it_%500==0 {eprintln!("it {}",it_);}
   let mm=3+rng.r(10) as u128; let k=mm-1; let l=1+rng.r(30) as u128; let ml=mm*l; let nw=1+rng.r(6) as usize;
   let mut w:Vec<u128>=vec![]; let mut tries=0; while w.len()<nw && tries<300 { tries+=1; let x= if rng.r(2)==0 {1+rng.r(3*ml as u64) as u128} else { let d=ml/ (1+rng.r(ml as u64) as u128 % 4+1).max(1); let d=d.max(1); let dd=if ml%d==0{d}else{1}; dd*(1+rng.r(6) as u128)}; if x%ml!=0 && !w.contains(&x) && !(1..=k).any(|j|j*l==x) {w.push(x);} }
   inst+=1;
   // per-speed count of bad units
   let units:Vec<u128>=(0..ml).filter(|&s|gcd(s,ml)==1).collect(); let ph=units.len() as u128;
   let mut sum=(0u128,1u128);
   for &x in &w { let g=gcd(x,ml); let m=ml/g; let bad=units.iter().filter(|&&s| { let r=(s*x)%ml; let rr=(r*m/ml*1)%m; let _=rr; let y=(s*(x/g))%m; near(y,m,mm)}).count() as u128;
      let pred= if m>mm { umm(m,mm)*ph/phi(m) } else {0};
      if m>mm { assert_eq!(bad,pred,"count mismatch"); } else { assert_eq!(bad,0); }
      cnt_ok+=1;
      if m>mm { sum=addf(sum,(umm(m,mm),phi(m))); } }
   let mut v:Vec<u128>=(1..=k).map(|j|j*l).collect(); v.extend(w.iter().cloned());
   let ml_ge=decide(&v,mm);
   if sum.0<sum.1 { hyp+=1; // some unit good for all
      let good=units.iter().any(|&s| v.iter().all(|&x|{ let y=(s*x)%ml; let d=y.min(ml-y); d*mm>=ml }));
      if good {hyp_good+=1;} if ml_ge {hyp_ml+=1;} }
   else { nothyp+=1; if !ml_ge {nothyp_lt+=1;} }
   if !ml_ge { // corollary: n+1 > (1+kappa)M  with kappa=1/2 min phi(m)/m over m_w>M
      let mut best:Option<(u128,u128)>=None; // min phi/m  as (phi,m)
      for &x in &w { let m=ml/gcd(x,ml); if m>mm { let c=(phi(m),m); best=Some(match best{None=>c,Some(b)=> if c.0*b.1<b.0*c.1 {c} else {b}}); } }
      let b=best.expect("ML<1/M but no w with m>M: contradiction with barrier");
      // n+1 > M + M*phi/(2m)  <=>  2m(n+1-M) > M phi
      let np1=(v.len() as u128)+1; cor_n+=1; if 2*b.1*(np1-mm)>mm*b.0 {cor_ok+=1;} else {println!("COROLLARY VIOLATION M={} L={} W={:?}",mm,l,w);} }
 }
 println!("random: {} instances, per-speed bad-unit counts all match ({}); hypothesis(sum<1) holds {} -> good unit exists {}, ML=1/M decided {} ; hypothesis fails {} of which ML<1/M {}; corollary checked {} ok {}",inst,cnt_ok,hyp,hyp_good,hyp_ml,nothyp,nothyp_lt,cor_n,cor_ok);
 assert!(hyp==hyp_good && hyp==hyp_ml);
 // sharpness
 for h in [5u128,7,11,13,17,19,23]{ let mm=h-1; let l=h; let ml=mm*l; let w:Vec<u128>=(1..=(h-1)/2).map(|b|b*ml/h).collect();
   let mut sum=(0u128,1u128); for &x in &w { let m=ml/gcd(x,ml); assert_eq!(m,h); assert_eq!(umm(h,mm),2); sum=addf(sum,(2,phi(h))); }
   let mut v:Vec<u128>=(1..mm).map(|j|j*l).collect(); v.extend(w.iter().cloned());
   let ge=decide(&v,mm);
   // control: drop b=1 (w=M): sum = 1-2/phi, ML = 1/M
   let mut v2=v.clone(); v2.retain(|&x|x!=mm*l/h); // remove b=1 speed (=M)
   let ge2=decide(&v2,mm);
   // control 2: remove another b
   println!("h={} sum={}/{} ML>=1/M for sharpness set: {} (must be false); without b=1: {} (must be true)",h,sum.0,sum.1,ge,ge2);
   assert!(sum.0==sum.1 && !ge && ge2);
 }
}
