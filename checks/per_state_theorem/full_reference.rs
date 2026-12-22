// copy of the earlier run full.rs (reference replaced when env NEWREF is set). the earlier run: full per-state reduction at toy size (the earlier run Prop perstate) + exact interval-refinement decider.
// i128, overflow checks ON. No floats. usage: full C M h p1,p2,p3 [N] [suite]
use std::collections::{BTreeSet,HashMap};
use std::env; use std::time::Instant;
type I=i128; type Q=(I,I);
fn gcd(a:I,b:I)->I{let(mut a,mut b)=(a.abs(),b.abs());while b!=0{let t=a%b;a=b;b=t;}a}
fn egcd(a:I,b:I)->(I,I,I){if b==0{(a,1,0)}else{let(g,x,y)=egcd(b,a%b);(g,y,x-(a/b)*y)}}
fn inv(a:I,m:I)->I{let(g,x,_)=egcd(a.rem_euclid(m),m);assert!(g==1,"inv {} {}",a,m);x.rem_euclid(m)}
fn is_prime(n:I)->bool{if n<2{return false;}let mut d=2;while d*d<=n{if n%d==0{return false;}d+=1;}true}
// ---- decider: exists t in [0,1] with ||t v|| >= dn/dd for all v ----
fn le(a:Q,b:Q)->bool{a.0*b.1<=b.0*a.1}
fn rec(sp:&[I],idx:usize,lo:Q,hi:Q,dn:I,dd:I,nodes:&mut u64)->Option<Q>{
    *nodes+=1; let v=sp[idx];
    let amin=(lo.0*v).div_euclid(lo.1)-1; let amax=(hi.0*v).div_euclid(hi.1);
    let mut a=amin;
    while a<=amax{
        let left:Q=(a*dd+dn,v*dd); let right:Q=((a+1)*dd-dn,v*dd);
        let nlo=if le(lo,left){left}else{lo}; let nhi=if le(hi,right){hi}else{right};
        if le(nlo,nhi){ if idx+1==sp.len(){return Some(nlo);} if let Some(w)=rec(sp,idx+1,nlo,nhi,dn,dd,nodes){return Some(w);} }
        a+=1;
    }
    None
}
fn verify(sp:&[I],t:Q,dn:I,dd:I)->bool{ sp.iter().all(|&v|{let w=(t.0*v).rem_euclid(t.1);let d=w.min(t.1-w);dd*d>=dn*t.1}) }
fn decide(sp:&BTreeSet<I>,dn:I,dd:I)->(bool,u64){
    let mut g=0; for &v in sp{g=gcd(g,v);} // t -> t/g reduces to primitive speeds; ML(V)=ML(V/g)
    let v:Vec<I>=sp.iter().map(|&x|x/g).collect();
    let v2=v.clone();
    std::thread::Builder::new().stack_size(1<<30).spawn(move||{
        let mut nodes=0u64; let r=rec(&v2,0,(0,1),(1,1),dn,dd,&mut nodes);
        match r{Some(t)=>{assert!(verify(&v2,t,dn,dd),"witness fails");(true,nodes)},None=>(false,nodes)}
    }).unwrap().join().unwrap()
}
// brute-force self test of decider
fn selftest(){
    let mut s:u64=88172645463325252; let mut rnd=|m:u64|->u64{s^=s<<13;s^=s>>7;s^=s<<17;s%m};
    let mut cnt=(0,0);
    for _ in 0..3000{ let n=1+rnd(5) as usize; let mut set=BTreeSet::new(); while set.len()<n{set.insert(1+rnd(40) as I);}
        let dd=2+rnd(30) as I; let dn=1+rnd((dd/2) as u64) as I;
        let d=decide(&set,dn,dd).0;
        // brute: candidate t = (l*dd+dn)/(v*dd) for each v, l; and also check by grid
        let vs:Vec<I>=set.iter().cloned().collect(); let mut br=false;
        'o: for &v in &vs{for l in 0..v{let t:Q=(l*dd+dn,v*dd); if verify(&vs,t,dn,dd){br=true;break 'o;}}}
        assert!(d==br,"MISMATCH {:?} {}/{}",vs,dn,dd); if br{cnt.0+=1}else{cnt.1+=1}}
    println!("decider selftest: 3000 agree ({} feasible, {} infeasible)",cnt.0,cnt.1);
}
#[derive(Clone)] struct P{c:I,m:I,h:I,primes:Vec<I>,pp:I,l:I,lam:I,n:I,z:I}
#[derive(Clone)] struct Cfg{ classes:Vec<usize>, refs:Vec<I>, unary:bool, jone:bool, z1one:bool, nclock:I, offs:bool }
struct Ctx{p:P, memo:HashMap<(I,I,I,I,I),Option<I>>, fails:u64}
fn dist_ok(m:I,w:I,den:I)->bool{ let d=w.min(den-w); m*d>=den } // dist>=1/m
impl Ctx{
  fn u_of(&self,x:I,r:I,q:I)->I{ let h=self.p.h; let mm=(((x*inv(r,q)-1).rem_euclid(q))*inv(h%q,q))%q; 1+h*mm }
  fn adm(&self,z0:I,j:I,r:I,q:I,d:&[I])->bool{ let hq=self.p.h*q; d.iter().all(|&x| if x%q==r%q {true} else { let u=self.u_of(x,r,q); dist_ok(self.p.m,((z0*j)%hq)*u%hq,hq)}) }
  fn dset(&self,r:I,q:I,unary:bool)->Vec<I>{
    if unary{ vec![1,2,r] } else {
      let nm=1usize<<self.p.primes.len(); let mut v=vec![];
      for mask in 0..nm{ let mut x=0; for(l,&pl)in self.p.primes.iter().enumerate(){let res=1+((mask>>l)&1) as I; let ql=q/pl; x=(x+res*ql%q*inv(ql%pl,pl))%q;} v.push(x);} v } }
  fn joff(&mut self,b:I,z1:I,r:I,q:I,unary:bool)->Option<I>{
    let key=(b,z1,r,q,unary as I); if let Some(&v)=self.memo.get(&key){return v;}
    let d=self.dset(r,q,unary); let z0=b*z1; let mut res=None;
    for j in 1..=q{ if self.adm(z0,j,r,q,&d){res=Some(j);break;} }
    if res.is_none(){self.fails+=1;} self.memo.insert(key,res); res }
  fn jzero(&self,b:I,pl:I)->Option<I>{ let m=self.p.m; (1..pl).find(|&j| dist_ok(m,(b*j)%pl,pl)&&dist_ok(m,(2*b*j)%pl,pl)) }
  fn class_x(&self,mask:usize)->I{ let q=self.p.pp; let mut x=0; for(l,&pl)in self.p.primes.iter().enumerate(){let res=1+((mask>>l)&1) as I; let ql=q/pl; x=(x+res*ql%q*inv(ql%pl,pl))%q;} x }
  fn build(&mut self,cfg:&Cfg)->BTreeSet<I>{
    let p=self.p.clone(); let mut s=BTreeSet::new();
    for j in 1..=cfg.nclock{ if j%p.m!=0{ s.insert(j*p.l);} }
    let un=p.lam/p.h;
    if std::env::var("NEWREF").is_ok() && !cfg.refs.is_empty() { // the earlier run: u = k h + c', 0<=k<=2C-2
        let lo=(p.h+p.m-1)/p.m; for k in 0..=(2*p.c-2){ for cp in lo..=(p.h-1)/2{ s.insert((k*p.h+cp)*un);} } }
    else { for &bp in &cfg.refs{ let ib=inv(bp,p.h); let lo=(p.h+p.m-1)/p.m; for cp in lo..=(p.h-1)/2{ let c=(ib*cp)%p.h; s.insert(bp*c*un);} } }
    for b in 1..=2*p.c-1{ for &pl in &p.primes{ let j=self.jzero(b,pl).expect("no V0 offset"); s.insert(b*j*(p.lam/pl)); } }
    let mut pairs=vec![]; for b in 1..=2*p.c-1{ let mut z1=1; while b*z1<=p.z{ if !cfg.z1one||z1==1{pairs.push((b,z1));} z1+=1; } }
    // exclusions
    let mut excl:Vec<(I,I,bool)>=vec![]; // (r,q,unary)
    if cfg.unary{ for &pl in &p.primes{ for r in 3..pl{ excl.push((r,pl,true)); } } }
    for &mask in &cfg.classes{ excl.push((self.class_x(mask),p.pp,false)); }
    for &(b,z1) in &pairs{ for &(r,q,un_) in &excl{
        let hq=p.h*q; let j=if cfg.jone{1}else{ match self.joff(b,z1,r,q,un_){Some(j)=>j,None=>1} };
        let ms=((r-1).rem_euclid(q)*inv(p.h%q,q))%q; let sh=1+p.h*ms; assert!(sh%p.h==1&&(sh-r).rem_euclid(q)==0);
        let e=((z1*j)%hq)*inv(sh,hq)%hq; assert!(e>0);
        let unit=p.lam/hq; assert!(unit*hq==p.lam); s.insert(b*e*unit); } }
    s }
}
fn show(tag:&str,sp:&BTreeSet<I>,dn:I,dd:I,dl:&str,expect:&str)->bool{
    let t=Instant::now(); let(f,nodes)=decide(sp,dn,dd);
    println!("{:<58} n={:<6} maxv={:<12} test ML>={:<10} -> {:<10} expect {:<22} nodes={} {}ms",tag,sp.len(),sp.iter().next_back().unwrap(),dl,if f{"FEASIBLE"}else{"INFEASIBLE"},expect,nodes,t.elapsed().as_millis());
    f }
fn main(){
    let a:Vec<String>=env::args().collect();
    if a.len()>1&&a[1]=="selftest"{selftest();return;}
    let c:I=a[1].parse().unwrap(); let m:I=a[2].parse().unwrap(); let h:I=a[3].parse().unwrap();
    let primes:Vec<I>=a[4].split(',').map(|x|x.parse().unwrap()).collect();
    let z=4*c; assert!(is_prime(h)); for &q in &primes{assert!(is_prime(q)&&q>z&&q!=h&&m%q!=0);}
    let pp:I=primes.iter().product(); let l=h*pp; let lam=m*l;
    let n:I=if a.len()>5{a[5].parse().unwrap()}else{4*c*c*m};
    let suite:&str=if a.len()>6{&a[6]}else{"all"};
    println!("=== NEWREF={} C={} M={} h={} primes={:?} P={} Z={} N={} Lambda={}",std::env::var("NEWREF").is_ok(),c,m,h,primes,pp,z,n,lam);
    println!("hypotheses: h prime >= 8CM: {} ; h>=40CM: {} ; M>=64: {} ; N>=4C^2M: {} ; p_i>Z: true",h>=8*c*m,h>=40*c*m,m>=64,n>=4*c*c*m);
    let nm=1usize<<primes.len();
    let mut ctx=Ctx{p:P{c,m,h,primes:primes.clone(),pp,l,lam,n,z},memo:HashMap::new(),fails:0};
    let full=Cfg{classes:(0..nm).collect(),refs:(1..=2*c-1).collect(),unary:true,jone:false,z1one:false,nclock:n,offs:true};
    let nofail=|ctx:&Ctx,tag:&str|{println!("offset-search failures (no admissible j in [1,q]) so far [{}]: {}",tag,ctx.fails);};
    // solvable: exclude all classes but the last; satisfying class = mask nm-1
    let mut yes=full.clone(); yes.classes=(0..nm-1).collect();
    let sp_yes=ctx.build(&yes); nofail(&ctx,"yes");
    // independent direct witness check for the satisfying assignment
    { let x=ctx.class_x(nm-1); // a0 = 1 mod M, 1 mod h, x mod P
      let mm=m; let mut a0=0; let mods=[(1,mm),(1,h),(x,pp)]; let tot=mm*h*pp; for &(r,md) in &mods{ let q=tot/md; a0=(a0+r*q%tot*inv(q%md,md))%tot; }
      assert!(a0%mm==1&&a0%h==1&&(a0-x).rem_euclid(pp)==0);
      // t = a0/lam ; lam = M*h*P = tot
      assert!(lam==tot); let mut dm=lam; for &v in &sp_yes{ let w=(a0*v).rem_euclid(lam); let d=w.min(lam-w); if d<dm{dm=d;} } let worst=(lam,dm);
      // worst=(lam,dmin): min dist = dmin/lam
      println!("direct witness t=a0/Lambda for x={} (class {}): min_v ||tv|| = {}/{}  (>=1/M iff {}) ",x,nm-1,worst.1,lam, m*worst.1>=lam); }
    if suite=="ml"{
        let dd=c*m*64; // grid 1/dd
        let mut variants:Vec<(String,Cfg)>=vec![];
        variants.push(("YES (7 clauses)".into(),yes.clone()));
        variants.push(("NO (8 clauses)".into(),full.clone()));
        let mut v=full.clone(); v.refs=vec![]; variants.push(("NO, no reference".into(),v));
        for b in 1..=2*c-1{ let mut v=full.clone(); v.refs=vec![b]; variants.push((format!("NO, ref family b'={} only",b),v)); }
        let mut v=full.clone(); v.z1one=true; variants.push(("NO, natural pairs z1=1 only".into(),v));
        let mut v=full.clone(); v.jone=true; variants.push(("NO, j=1 everywhere".into(),v));
        let mut v=full.clone(); v.unary=false; variants.push(("NO, no unary exclusions".into(),v));
        let mut v=full.clone(); v.classes=vec![]; v.unary=false; variants.push(("clock+ref+V0 only (no exclusions)".into(),v));
        let mut v=full.clone(); v.classes=vec![]; v.unary=false; v.refs=vec![]; variants.push(("clock+V0 only".into(),v));
        for (name,cfg) in variants{
            let sp=ctx.build(&cfg); let t=Instant::now();
            // largest k in [0,dd/2] with feasible(k/dd); feasible(0) true
            let (mut lo,mut hi)=(0 as I,dd/2+1); // lo feasible, hi infeasible
            let mut nodes_tot=0u64;
            while hi-lo>1{ let mid=(lo+hi)/2; let(f,nd)=decide(&sp,mid,dd); nodes_tot+=nd; if f{lo=mid}else{hi=mid} }
            println!("ML bracket: {:<40} n={:<6} ML in [{}/{}, {}/{})  = [{:.5}, {:.5})  ; 1/M={:.5} 1/(CM)={:.5}  nodes={} {}ms",name,sp.len(),lo,dd,hi,dd,lo as f64/dd as f64,hi as f64/dd as f64,1.0/m as f64,1.0/(c*m) as f64,nodes_tot,t.elapsed().as_millis());
        }
        return;
    }
    if suite=="all"||suite=="yes"{
        show("YES (7 of 8 clauses; solvable)",&sp_yes,1,m,"1/M","FEASIBLE");
        show("YES above 1/M (1001/1000 * 1/M)",&sp_yes,1001,1000*m,"1.001/M","INFEASIBLE (ML=1/M)");
        let mut y0=full.clone(); y0.classes=vec![]; let s0=ctx.build(&y0);
        show("YES unary only (no clauses)",&s0,1,m,"1/M","FEASIBLE");
        let mut cj=yes.clone(); cj.jone=true; let sj=ctx.build(&cj);
        show("CONTROL j=1 on all families, solvable",&sj,1,m,"1/M","(control: may fail)");
    }
    if suite=="refonly"{
        for b in 1..=2*c-1{ let mut c3=full.clone(); c3.refs=vec![b]; show(&format!("CONTROL NO, reference family b'={} only",b),&ctx.build(&c3),1,c*m,"1/(CM)","(control)"); }
        return;
    }
    if suite=="no1"{
        let sp_no=ctx.build(&full);
        show("NO (all classes excluded; unsolvable)",&sp_no,1,c*m,"1/(CM)","INFEASIBLE");
        let mut c5=full.clone(); c5.classes=(0..nm-1).collect(); show("CONTROL NO minus one clause (solvable) at 1/(CM)",&ctx.build(&c5),1,c*m,"1/(CM)","FEASIBLE");
        let mut c7=full.clone(); c7.unary=false; show("CONTROL NO, no unary exclusions",&ctx.build(&c7),1,c*m,"1/(CM)","FEASIBLE (must fail)");
        let mut c1=full.clone(); c1.jone=true; show("CONTROL NO with j=1 everywhere",&ctx.build(&c1),1,c*m,"1/(CM)","INFEASIBLE (sound for any j)");
        let mut c2=full.clone(); c2.refs=vec![]; show("CONTROL NO, no reference",&ctx.build(&c2),1,c*m,"1/(CM)","(control)");
        return;
    }
    if suite=="all"||suite=="no"{
        let sp_no=ctx.build(&full);
        show("NO (8 of 8 clauses; unsolvable)",&sp_no,1,c*m,"1/(CM)","INFEASIBLE");
        let mut c1=full.clone(); c1.jone=true; show("CONTROL NO with j=1 everywhere",&ctx.build(&c1),1,c*m,"1/(CM)","INFEASIBLE (sound for any j)");
        let mut c2=full.clone(); c2.refs=vec![]; show("CONTROL NO, no reference",&ctx.build(&c2),1,c*m,"1/(CM)","FEASIBLE (must fail)");
        for b in 1..=2*c-1{ let mut c3=full.clone(); c3.refs=vec![b]; show(&format!("CONTROL NO, reference family b'={} only",b),&ctx.build(&c3),1,c*m,"1/(CM)","(control)"); }
        let mut c4=full.clone(); c4.z1one=true; show("CONTROL NO, natural pairs z1=1 only",&ctx.build(&c4),1,c*m,"1/(CM)","FEASIBLE? (control)");
        let mut c5=full.clone(); c5.classes=(0..nm-1).collect(); show("CONTROL NO minus one clause (solvable) at 1/(CM)",&ctx.build(&c5),1,c*m,"1/(CM)","FEASIBLE");
        let mut c6=full.clone(); c6.nclock=2*c*m; show(&format!("CONTROL NO, short clock N={}",2*c*m),&ctx.build(&c6),1,c*m,"1/(CM)","(control)");
        nofail(&ctx,"all");
    }
}
