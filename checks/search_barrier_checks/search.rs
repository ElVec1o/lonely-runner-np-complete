// independent review checks own exact test of the dyadic search (Prop. search). i128 fractions with checked ops.
use std::cmp::Ordering;
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
struct F{n:i128,d:i128}
fn gcd(a:i128,b:i128)->i128{ if b==0 {a.abs()} else {gcd(b,a%b)} }
impl F{
 fn new(n:i128,d:i128)->F{ assert!(d!=0); let g=gcd(n,d).max(1); let s=if d<0{-1}else{1}; F{n:s*n/g,d:s*d/g} }
 fn i(n:i128)->F{F{n,d:1}}
 fn add(self,o:F)->F{ let l=self.d/gcd(self.d,o.d); let d=l.checked_mul(o.d).unwrap(); F::new(self.n.checked_mul(d/self.d).unwrap()+o.n.checked_mul(d/o.d).unwrap(),d)}
 fn neg(self)->F{F{n:-self.n,d:self.d}}
 fn sub(self,o:F)->F{self.add(o.neg())}
 fn mul(self,o:F)->F{ F::new(self.n.checked_mul(o.n).unwrap(), self.d.checked_mul(o.d).unwrap())}
 fn div(self,o:F)->F{ F::new(self.n.checked_mul(o.d).unwrap(), self.d.checked_mul(o.n).unwrap())}
 fn cmp(self,o:F)->Ordering{ (self.n.checked_mul(o.d).unwrap()).cmp(&o.n.checked_mul(self.d).unwrap()) }
 fn floor(self)->i128{ self.n.div_euclid(self.d) }
 fn ceil(self)->i128{ -((-self.n).div_euclid(self.d)) }
 fn frac(self)->F{ self.sub(F::i(self.floor())) }
 fn min(self,o:F)->F{ if self.cmp(o)==Ordering::Greater {o} else {self} }
 fn max(self,o:F)->F{ if self.cmp(o)==Ordering::Less {o} else {self} }
}
fn dist(x:F)->F{ let f=x.frac(); f.min(F::i(1).sub(f)) }
fn good(t:F,v:&[i128],dl:F)->bool{ v.iter().all(|&w| dist(t.mul(F::i(w))).cmp(dl)!=Ordering::Less) }
// closed form G_v(x)
fn g(v:i128,x:F,dl:F)->F{
 let u=x.mul(F::i(v)); let fl=u.floor(); let fr=u.frac();
 let a=F::i(2*fl).mul(dl); let b=fr.min(dl); let c=F::i(0).max(fr.sub(F::i(1).sub(dl)));
 a.add(b).add(c).div(F::i(v))
}
// direct measure of bad set in [0,x) by arcs
fn g_direct(v:i128,x:F,dl:F)->F{
 let mut tot=F::i(0);
 for s in 0..=v{ let lo=F::new(s,v).sub(dl.div(F::i(v))); let hi=F::new(s,v).add(dl.div(F::i(v)));
  let lo=lo.max(F::i(0)); let hi=hi.min(x); if hi.cmp(lo)==Ordering::Greater {tot=tot.add(hi.sub(lo));} }
 tot
}
fn gp(v:i128,vmin:i128,x:F,dl:F)->F{
 let base=g(v,x,dl); if v==vmin || vmin<0 {return base;}
 let r=dl.div(F::i(v));
 base.sub(x.min(r)).sub(F::i(0).max(x.sub(F::i(1)).add(r)))
}
// returns None if refused / failed
fn search(v:&[i128],dl:F,modify:bool,stats:&mut u32)->Option<F>{
 let n=v.len() as i128;
 if n==1 { return Some(F::new(1,2*v[0])); }
 let vmin=*v.iter().min().unwrap(); let vmax=*v.iter().max().unwrap();
 let vm= if modify {vmin} else {-1};
 let mu=|x:F,y:F|->F{ let mut s=F::i(0); for &w in v { s=s.add(gp(w,vm,y,dl).sub(gp(w,vm,x,dl))); } s};
 let mut a:i128=0; let mut j:u32=0; // interval [a/2^j,(a+1)/2^j)
 let one=F::i(1);
 if mu(F::i(0),one).cmp(one)!=Ordering::Less {return None;}
 let mut e=0u32; while (1i128<<e)<vmax {e+=1;} let jj=e+1;
 while j<jj{
   let lo=F::new(a,1<<j); let mid=F::new(2*a+1,1<<(j+1)); let hi=F::new(a+1,1<<j);
   let ml=mu(lo,mid); let mr=mu(mid,hi);
   if ml.cmp(mr)!=Ordering::Greater { a=2*a; } else { a=2*a+1; }
   j+=1;
 }
 *stats=(*stats).max(j);
 let x0=F::new(a,1<<j); let x1=F::new(a+1,1<<j);
 let mut cands=vec![x0];
 for &w in v { let s=x0.mul(F::i(w)).sub(dl).ceil(); let t=F::i(s).add(dl).div(F::i(w)); if t.cmp(x0)!=Ordering::Less && t.cmp(x1)==Ordering::Less {cands.push(t);} }
 for t in cands { if good(t,v,dl){return Some(t);} }
 None
}
fn decide(v:&[i128],dl:F)->bool{
 for &w in v { for s in 0..w { let t=F::i(s).add(dl).div(F::i(w)); if good(t,v,dl){return true;} } } false
}
struct Rng(u64);
impl Rng{ fn next(&mut self)->u64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; self.0 } fn r(&mut self,m:u64)->u64{ self.next()%m } }
fn main(){
 let mut rng=Rng(88172645463325252);
 let (mut total,mut okc,mut sets)=(0u64,0u64,0u64); let mut maxj=0u32;
 // exhaustive subsets of {1..14}, size 1..6
 for mask in 1u32..(1<<14){ if mask.count_ones()>6 {continue;}
   let v:Vec<i128>=(0..14).filter(|i|mask>>i&1==1).map(|i|i as i128+1).collect(); let n=v.len() as i128;
   sets+=1;
   let mut ds=vec![F::new(1,2*n)];
   for q in [3i128,5,7,11,13,17,23,29,31,41,60,97]{ // largest p/q <= 1/(2n)
      let p=q/(2*n); if p>=1 { ds.push(F::new(p,q)); } }
   // also strictly below
   ds.push(F::new(1,2*n+1));
   for dl in ds { total+=1; let mut st=0;
     match search(&v,dl,true,&mut st){ Some(t)=>{ assert!(good(t,&v,dl),"INVALID output {:?} {:?}",v,dl); okc+=1; maxj=maxj.max(st);} None=>{ println!("FAIL {:?} delta={:?}",v,dl); } } }
 }
 println!("exhaustive: sets={} instances={} ok={}  max halvings={}",sets,total,okc,maxj);
 // random large speeds up to 2^10 or base(<2^30)*small, n<=4, delta=1/(2n) and random below
 let (mut t2,mut o2)=(0u64,0u64);
 for _ in 0..4000{ let n=1+rng.r(4) as usize; let mut v:Vec<i128>=vec![]; let base= if rng.r(2)==0 {1} else {1+rng.r(1<<16) as i128}; while v.len()<n{ let w=base*(1+rng.r(if base==1 {1<<10} else {12}) as i128); if !v.contains(&w){v.push(w);} }
   let nn=n as i128; let q=2*nn+rng.r(200) as i128; let dl=if rng.r(3)==0 {F::new(1,2*nn)} else {let p=1; F::new(p,q.max(2*nn))};
   t2+=1; let mut st=0; match search(&v,dl,true,&mut st){Some(t)=>{assert!(good(t,&v,dl)); o2+=1;} None=>println!("FAIL big {:?} {:?}",v,dl)} }
 println!("random big: {}/{}",o2,t2);
 // G closed form vs direct
 let mut bad=0; for _ in 0..3000{ let v=1+rng.r(30) as i128; let q=2+rng.r(40) as i128; let p=1+rng.r((q/2) as u64) as i128; let dl=F::new(p,q); if dl.cmp(F::new(1,2))==Ordering::Greater {continue;} let x=F::new(rng.r(1000) as i128,1000); if g(v,x,dl)!=g_direct(v,x,dl){bad+=1;} }
 println!("G closed form mismatches: {}",bad);
 // repeated ratios / multiples: explicit
 for v in [vec![1,2,4,8,16],vec![3,6,9,12],vec![5,10,15,20,25,30],vec![7,14,21,28,35,42,49]]{ let n=v.len() as i128; let mut st=0; let t=search(&v,F::new(1,2*n),true,&mut st).unwrap(); assert!(good(t,&v,F::new(1,2*n))); println!("ratio set {:?} ok t={:?}",v,t); }
 // controls: delta above ML must never yield a valid output; delta in (1/(2n), ML] may fail
 let (mut c_above,mut c_valid,mut c_mid,mut c_midfail)=(0,0,0,0);
 for mask in 1u32..(1<<10){ if mask.count_ones()>5 {continue;}
   let v:Vec<i128>=(0..10).filter(|i|mask>>i&1==1).map(|i|i as i128+1).collect(); let n=v.len() as i128;
   for q in [7i128,9,11,13,19,23,37]{ for p in 1..=q/2 { let dl=F::new(p,q); let feasible=decide(&v,dl);
      let mut st=0; let r=search(&v,dl,true,&mut st);
      if !feasible { c_above+=1; if let Some(t)=r { if good(t,&v,dl){c_valid+=1;} } }
      else if dl.cmp(F::new(1,2*n))==Ordering::Greater { c_mid+=1; if r.is_none(){c_midfail+=1;} } } } }
 println!("control: infeasible deltas {} valid outputs {} (must be 0); feasible-but-above-1/(2n): {} of which algorithm failed {} (shows invariant is needed)",c_above,c_valid,c_mid,c_midfail);
 // control: no modification at delta=1/(2n): refused
 let mut ref_=0; let mut tot=0; for mask in 1u32..(1<<8){ if mask.count_ones()<2 {continue;} let v:Vec<i128>=(0..8).filter(|i|mask>>i&1==1).map(|i|i as i128+1).collect(); let n=v.len() as i128; tot+=1; let mut st=0; if search(&v,F::new(1,2*n),false,&mut st).is_none(){ref_+=1;} }
 println!("control no-modification at delta=1/(2n): refused {}/{}",ref_,tot);
}
