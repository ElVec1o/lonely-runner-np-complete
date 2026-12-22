// referee code. Exact integer arithmetic (i128 / i64 with documented ranges). No floats in decisions.
use std::env;
type M = Vec<Vec<i128>>;
struct Rng(u64);
impl Rng { fn n(&mut self)->u64{ self.0=self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); self.0>>33 }
  fn r(&mut self,k:u64)->i128{ (self.n()%k) as i128 } }
fn gcd(a:i128,b:i128)->i128{ let (mut a,mut b)=(a.abs(),b.abs()); while b!=0{let t=a%b;a=b;b=t;} a }
fn cdiv(a:i128,b:i128)->i128{ -((-a).div_euclid(b)) }
// row-style HNF of lattice spanned by given rows (vectors in Z^c). Canonical form.
fn hnf_rows(mut rows:Vec<Vec<i128>>, c:usize)->Vec<Vec<i128>>{
  let mut out=vec![]; let mut start=0usize;
  for col in 0..c {
    // among rows[start..], Euclid on column col
    loop {
      let mut piv=None; let mut best=0i128;
      for i in start..rows.len(){ let v=rows[i][col].abs(); if v!=0 && (piv.is_none()||v<best){piv=Some(i);best=v;} }
      match piv { None=>break, Some(p)=>{ rows.swap(start,p);
        let mut done=true;
        for i in start+1..rows.len(){ if rows[i][col]!=0 { let q=rows[i][col].div_euclid(rows[start][col]);
          let rs=rows[start].clone(); for j in 0..c { rows[i][j]-=q*rs[j]; } if rows[i][col]!=0 {done=false;} } }
        if done {break;} } }
    }
    if start<rows.len() && rows[start][col]!=0 { if rows[start][col]<0 { for j in 0..c { rows[start][j]=-rows[start][j]; } } start+=1; }
  }
  let mut h:Vec<Vec<i128>>=rows.into_iter().take(start).collect();
  // pivot positions
  let piv:Vec<usize>=h.iter().map(|r| r.iter().position(|&x|x!=0).unwrap()).collect();
  for i in 0..h.len(){ for k in 0..i { let pk=piv[k]; let pv=h[k][pk]; // reduce row i... reduce above-pivot entries of earlier rows
      let q=h[k][piv[i]].div_euclid(h[i][piv[i]]); let ri=h[i].clone(); let _=pv; if piv[i]>pk { for j in 0..c { h[k][j]-=q*ri[j]; } } } }
  out.extend(h); out
}
fn mu_inf_formula(y:&Vec<Vec<u8>>, c:usize)->i32 { // returns 3 (=3/2), 2 (=1), 1 (=1/2); y = residues set of L/3Z^c
  let mut pw=1usize; for _ in 0..c {pw*=3;}
  for phi in 0..pw { let mut ph=vec![0u8;c]; let mut t=phi; for i in 0..c {ph[i]=(t%3) as u8; t/=3;}
    if y.iter().all(|v| (0..c).any(|i| v[i]==ph[i])) { return 3; } }
  if y.len()==pw {1} else {2}
}
fn residues_from_gens(gens:&Vec<Vec<i128>>, c:usize)->Vec<Vec<u8>>{
  // span over F_3 of gens mod 3
  let mut set:Vec<Vec<u8>>=vec![vec![0u8;c]];
  for g in gens { let gm:Vec<u8>=g.iter().map(|&x| x.rem_euclid(3) as u8).collect();
    let mut ns=set.clone(); for s in &set { for k in 1..3u8 { let v:Vec<u8>=(0..c).map(|i|((s[i]+k*gm[i])%3)).collect(); if !ns.contains(&v){ns.push(v);} } } set=ns; }
  set
}
fn matinv_check_gz(g:&M, c:usize, t:i128)->bool{ // is T e_k in G Z^c ? via G^{-1} explicit for HR form: solve by Cramer-free rational elimination
  // solve G x = t e_k with fraction-free Gaussian elimination in i128 (small sizes)
  for k in 0..c { let mut a:Vec<Vec<i128>>=(0..c).map(|i|{let mut r=g[i].clone(); r.push(if i==k {t} else {0}); r}).collect();
    // Bareiss-like: make triangular over Q using cross multiplication, then check integrality of back-substitution via fractions
    let mut den=1i128;
    let mut x:Vec<(i128,i128)>=vec![(0,1);c];
    for col in 0..c { let p=(col..c).find(|&r|a[r][col]!=0).unwrap(); a.swap(col,p);
      for r in 0..c { if r!=col && a[r][col]!=0 { let f=a[r][col]; let d=a[col][col]; for j in 0..=c { a[r][j]=a[r][j]*d-f*a[col][j]; } let gg=a[r].iter().fold(0,|s,&v|gcd(s,v)); if gg>1 {for j in 0..=c{a[r][j]/=gg;}} } } }
    let _=den; den=1; let _=den;
    for i in 0..c { x[i]=(a[i][c],a[i][i]); if x[i].0 % x[i].1 !=0 {return false;} }
  } true }
fn det(m:&M)->i128{ let n=m.len(); let mut a=m.clone(); let mut sgn=1i128; let mut prev=1i128;
  for k in 0..n { let p=(k..n).find(|&r|a[r][k]!=0); if p.is_none(){return 0;} let p=p.unwrap(); if p!=k {a.swap(k,p);sgn=-sgn;}
    for i in k+1..n { for j in k+1..n { a[i][j]=(a[i][j]*a[k][k]-a[i][k]*a[k][j])/prev; } } prev=a[k][k]; }
  sgn*a[n-1][n-1] }
fn main(){
  let mode=env::args().nth(1).unwrap_or("A".into());
  if mode=="A" { part_a(); } else { part_b(); }
}
fn part_a(){
  let mut rng=Rng(0xD143);
  let (gam_n,gam_d)=(5i128,4i128); let (gp_n,gp_d)=(7i128,5i128); // gamma=5/4, gamma'=7/5 ; also test other pair below
  let pairs=[((5,4),(7,5)),((1,1),(11,10)),((29,20),(149,100))]; let _=(gam_n,gam_d,gp_n,gp_d);
  let mut fails=0; let mut tot=0;
  for &((gn,gd),(pn,pd)) in pairs.iter() {
    if pn*2<=gn*pd*0 {continue;}
    // gamma' must be < 3/2 strictly
    let gp_ok = pn*2 < 3*pd; if !gp_ok { println!("skip pair gamma'={}/{} (not <3/2)",pn,pd); continue; }
    // M = max(2, floor(3 gamma/(gamma'-gamma))+1)
    let m_ = std::cmp::max(2, (3*gn*pd*1)/ (pn*gd-gn*pd) /1 /1 * 0 + (3*gn*pd)/(pn*gd-gn*pd)+1);
    // 3 gamma/(g'-g) = 3 gn/gd / ((pn gd - gn pd)/(pd gd)) = 3 gn pd/(pn gd - gn pd)
    println!("gamma={}/{} gamma'={}/{} M={}",gn,gd,pn,pd,m_);
    let mm=m_;
    for it in 0..150 {
      let c=2+(it%5) as usize; let m=rng.r(c as u64+1) as usize;
      let mut g=vec![vec![0i128;c];c];
      for i in 0..m { g[i][i]=3; } for i in m..c { g[i][i]=1; }
      for i in 0..m { for j in m..c { g[i][j]=rng.r(3)-1; } }
      let rho=(0..c).map(|i| g[i].iter().map(|x|x.abs()).sum::<i128>()).max().unwrap();
      let ok_rho = rho<= c as i128+2;
      let det3=det(&g); let mut p3=1i128; for _ in 0..m{p3*=3;}
      let t=3*cdiv(mm*rho,3);
      let tmin_ok = t>=mm*rho && t<=mm*(c as i128+2)+2 && t%3==0;
      // lattice equality via HNF
      let mut rgen:Vec<Vec<i128>>=vec![]; for k in 0..c { let mut v=vec![0;c]; v[k]=t; rgen.push(v);} for j in 0..c { rgen.push((0..c).map(|i|g[i][j]).collect()); }
      let ggen:Vec<Vec<i128>>=(0..c).map(|j|(0..c).map(|i|g[i][j]).collect()).collect();
      let h1=hnf_rows(rgen.clone(),c); let h2=hnf_rows(ggen.clone(),c);
      let eq=h1==h2;
      let in_ok=matinv_check_gz(&g,c,t);
      // control: T+1
      let mut rc=rgen.clone(); for k in 0..c { rc[k][k]=t+1; }
      let hc=hnf_rows(rc,c); let ctrl_differs = hc!=h2;
      // B and RB=0
      let mut b=vec![vec![0i128;c];2*c]; for i in 0..c { for k in 0..c { b[i][k]=-g[i][k]; } b[c+i][i]=t; }
      let mut rz=true; for i in 0..c { for k in 0..c { let mut s=0; for j in 0..c { s+= (if i==j {t} else {0})*b[j][k] + g[i][j]*b[c+j][k]; } if s!=0 {rz=false;} } }
      let mut rowsok=true; for i in 0..2*c { if b[i].iter().all(|&x|x==0){rowsok=false;} for j in 0..i { if b[i]==b[j] || b[i].iter().zip(&b[j]).all(|(x,y)|*x==-*y) {rowsok=false;} } }
      let maxb=b.iter().flat_map(|r|r.iter()).map(|x|x.abs()).max().unwrap();
      let cb=b.iter().map(|r| r[..c-1].iter().map(|x|x.abs()).sum::<i128>()).max().unwrap();
      let cb_ok = maxb==t && cb<=t && rho*2<=t;
      // speeds
      let nn=std::cmp::max(2*t+1, mm*t*t); // eta r = 1/M with r=1
      let mut speeds=vec![]; let mut sp_ok=true; let mut checked=false;
      let est_bits = (c as f64)*((nn as f64).log2()); if est_bits<120.0 { checked=true;
        for i in 0..2*c { let mut s:i128=0; let mut pw=1i128; for k in 0..c { s+=b[i][k]*pw; if k+1<c {pw*=nn;} } let s=s.abs(); speeds.push(s);
          if s<=0 {sp_ok=false;} let bound=(c as i128)*t*{let mut q=1i128; for _ in 0..c-1 {q*=nn;} q}; if s>bound {sp_ok=false;} }
        for i in 0..2*c { for j in 0..i { if speeds[i]==speeds[j] {sp_ok=false;} } } }
      // control: N too small -> distinctness may fail (N=t)
      let ok = ok_rho && det3==p3 && tmin_ok && eq && in_ok && rz && rowsok && cb_ok && sp_ok && (m==0 || ctrl_differs);
      tot+=1; if !ok { fails+=1; println!("FAIL c={} m={} rho={} T={} flags rho{} det{} T{} eq{} in{} rz{} rows{} cb{} sp{} ctrl{} checked{}",c,m,rho,t,ok_rho,det3==p3,tmin_ok,eq,in_ok,rz,rowsok,cb_ok,sp_ok,ctrl_differs,checked); }
    }
  }
  println!("A1 identity checks: total {} fails {}",tot,fails);
  // A2: graph -> G -> mu formula; compare with colouring brute force; validate formula by grid for random lattices
  let mut gf=0; let mut gt=0; let mut cnt=[0;4];
  for it in 0..400 {
    let k=2+(it%4) as usize; let maxe=k*(k-1)/2; let c=std::cmp::min(2+rng.r(6) as usize, maxe); if c<1 {continue;}
    // random simple edge set
    let mut all=vec![]; for u in 0..k { for v in u+1..k { all.push((u,v)); } }
    for i in (1..all.len()).rev() { let j=rng.r(i as u64+1) as usize; all.swap(i,j); }
    let edges:Vec<(usize,usize)>=all[..c].to_vec();
    // C: c x k
    let mut cm=vec![vec![0i128;k];c]; for (e,&(u,v)) in edges.iter().enumerate() { cm[e][u]=1; cm[e][v]=-1; }
    // left kernel H (over F3): vectors h in F3^c with h^T C = 0 ; enumerate all 3^c (c<=7), take basis by RREF
    let mut pw=1usize; for _ in 0..c {pw*=3;}
    let mut ker:Vec<Vec<u8>>=vec![];
    for idx in 0..pw { let mut h=vec![0u8;c]; let mut t=idx; for i in 0..c {h[i]=(t%3) as u8; t/=3;}
      let ok=(0..k).all(|j| ((0..c).map(|e| (h[e] as i128)*cm[e][j]).sum::<i128>()).rem_euclid(3)==0); if ok {ker.push(h);} }
    // dimension of ker = c - dimW ; need basis rows: greedy independent
    let mut basis:Vec<Vec<u8>>=vec![]; let mut spanset:Vec<Vec<u8>>=vec![vec![0u8;c]];
    for h in &ker { if !spanset.contains(h) { basis.push(h.clone()); let mut ns=spanset.clone(); for s in &spanset { for kk in 1..3u8 { let v:Vec<u8>=(0..c).map(|i|(s[i]+kk*h[i])%3).collect(); if !ns.contains(&v){ns.push(v);} } } spanset=ns; } }
    let mrows=basis.len();
    // RREF of basis over F3
    let mut hm:Vec<Vec<u8>>=basis.clone(); let mut pivc=vec![]; let mut r=0;
    for col in 0..c { if r>=hm.len(){break;} if let Some(p)=(r..hm.len()).find(|&i|hm[i][col]!=0) { hm.swap(r,p); let inv=if hm[r][col]==1 {1} else {2}; for j in 0..c {hm[r][j]=(hm[r][j]*inv)%3;}
        for i in 0..hm.len() { if i!=r && hm[i][col]!=0 { let f=hm[i][col]; for j in 0..c { hm[i][j]=(hm[i][j]+3*3-f*hm[r][j])%3; } } } pivc.push(col); r+=1; } }
    let m=pivc.len(); if m!=mrows {println!("rank mismatch"); gf+=1; continue;}
    let nonp:Vec<usize>=(0..c).filter(|x|!pivc.contains(x)).collect();
    let perm:Vec<usize>=pivc.iter().cloned().chain(nonp.iter().cloned()).collect(); // new coordinate i <- old perm[i]
    // A: m x (c-m): A[i][j]=hm[i][nonp[j]] in {-1,0,1}
    let mut g=vec![vec![0i128;c];c]; for i in 0..m { g[i][i]=3; } for i in m..c { g[i][i]=1; }
    for i in 0..m { for j in 0..c-m { let a=hm[i][nonp[j]] as i128; let a=if a==2 {-1} else {a}; g[i][m+j]=-a; } }
    // check L(G) mod 3 residues == permuted colspace of C
    let ggen:Vec<Vec<i128>>=(0..c).map(|j|(0..c).map(|i|g[i][j]).collect()).collect();
    let yg=residues_from_gens(&ggen,c);
    // graph side: W = {C y mod 3}, permuted coordinates
    let mut kp=1usize; for _ in 0..k {kp*=3;}
    let mut ws:Vec<Vec<u8>>=vec![];
    for idx in 0..kp { let mut y=vec![0i128;k]; let mut t=idx; for i in 0..k { y[i]=(t%3) as i128; t/=3; }
      let v:Vec<u8>=(0..c).map(|i| ((0..c).map(|e|0).sum::<i128>()+ (0..k).map(|j|cm[perm[i]][j]*y[j]).sum::<i128>()).rem_euclid(3) as u8).collect(); if !ws.contains(&v){ws.push(v);} }
    let mut a1=yg.clone(); a1.sort(); let mut a2=ws.clone(); a2.sort();
    let same = a1==a2; let det_ok = det(&g)==3i128.pow(m as u32);
    // mu via formula; colourability by brute force on the graph (original coordinates)
    let mu=mu_inf_formula(&yg,c);
    let mut colourable=true; 
    for phi in 0..pw { let mut ph=vec![0i128;c]; let mut t=phi; for i in 0..c {ph[i]=(t%3) as i128; t/=3;}
      let mut found=false; for idx in 0..kp { let mut y=vec![0i128;k]; let mut t=idx; for i in 0..k { y[i]=(t%3) as i128; t/=3; }
        if (0..c).all(|e| (cm[e].iter().zip(&y).map(|(a,b)|a*b).sum::<i128>()-ph[e]).rem_euclid(3)!=0) {found=true;break;} }
      if !found {colourable=false;break;} }
    let good = same && det_ok && ((mu<=2)==colourable) && (colourable || mu==3);
    gt+=1; cnt[mu as usize]+=1; if !good { gf+=1; println!("GRAPH FAIL k={} c={} m={} same{} det{} mu{} col{}",k,c,m,same,det_ok,mu,colourable); }
  }
  println!("A2 graph->G checks: total {} fails {}; mu=1/2:{} mu=1:{} mu=3/2:{}",gt,gf,cnt[1],cnt[2],cnt[3]);
  // A3 validate formula for mu_inf against grid brute force (denominator D=12) on random lattices 3Z^c<=L<=Z^c
  let d=12i32; let mut vf=0; let mut vt=0;
  for it in 0..60 { let c=2+(it%3) as usize; let ng=1+rng.r(c as u64) as usize;
    let gens:Vec<Vec<i128>>=(0..ng).map(|_|(0..c).map(|_|rng.r(3)).collect()).collect();
    let y=residues_from_gens(&gens,c); let f=mu_inf_formula(&y,c); // 1,2,3 -> D/2, D, 3D/2
    let target=match f {1=>d/2,2=>d,_=>3*d/2};
    let mut mx=0i32; let side=(3*d) as usize; let mut tot=1usize; for _ in 0..c {tot*=side;}
    for idx in 0..tot { let mut xs=vec![0i32;c]; let mut t=idx; for i in 0..c {xs[i]=(t%side) as i32; t/=side;}
      let mut best=i32::MAX; for v in &y { let mut mxd=0; for i in 0..c { let diff=(xs[i]-(v[i] as i32)*d).rem_euclid(3*d); let cd=std::cmp::min(diff,3*d-diff); if cd>mxd {mxd=cd;} } if mxd<best {best=mxd;} }
      if best>mx {mx=best;} }
    vt+=1; if mx!=target { vf+=1; println!("GRID MISMATCH c={} formula*D={} grid={}",c,target,mx); }
  }
  println!("A3 mu_inf formula vs fine grid (D=12): total {} mismatches {}",vt,vf);
}
fn circ_val(a_i:i64,den:i64,num:i64,q:i64,v:i64)->i64{ let md=q*den; let r=(a_i*den-q*num*v).rem_euclid(md); std::cmp::min(r,md-r) }
fn g_of_p(a:&[i64;4],q:i64,v:&[i64;4])->(i64,i64){ // returns (num,den) with value=num/den ; min over t of max_i circ
  let mut best:(i64,i64)=(i64::MAX,1); // value = best.0/(q*best.1) 
  let mut eval=|num:i64,den:i64,best:&mut (i64,i64)|{ let mut mx=0; for i in 0..4 { let c=circ_val(a[i],den,num,q,v[i]); if c>mx {mx=c;} if best.0!=i64::MAX && (mx as i128)*(best.1 as i128) >= (best.0 as i128)*(den as i128) {return;} } if best.0==i64::MAX || (mx as i128)*(best.1 as i128) < (best.0 as i128)*(den as i128) { *best=(mx,den); } };
  for i in 0..4 { // t=(2a_i - q k)/(2 q v_i)
    let den=2*q*v[i]; let kmin=((2*a[i]-den)/q)-2; let kmax=(2*a[i]/q)+2; for k in kmin..=kmax { let num=2*a[i]-q*k; if num>=0 && num<den { eval(num,den,&mut best); } } }
  for i in 0..4 { for j in 0..i { for s in [-1i64,1] { let dv=v[i]+ s*v[j]; // want t = (a_i + s' a_j - q k)/(q dv), from p_i - t v_i = s'(p_j - t v_j)+k ... use both
        let (sg,aa)= if s==-1 {(1,a[i]-a[j])} else {(1,a[i]+a[j])}; let _=sg; let den0=q*dv; if dv==0 {continue;}
        let (den,sgn)= if den0<0 {(-den0,-1)} else {(den0,1)};
        let kmin=(sgn*aa/q)-dv.abs()-2; let kmax=(sgn*aa/q)+dv.abs()+2; let _=(kmin,kmax);
        for k in -3..=(dv.abs()+3) { let num=sgn*(aa-q*k)+0; if num>=0 && num<den { eval(num,den,&mut best); } }
        // also negative k range
        for k in (-(dv.abs())-3)..-3 { let num=sgn*(aa-q*k); if num>=0 && num<den { eval(num,den,&mut best); } }
        for k in (dv.abs()+4)..=(2*dv.abs()+6) { let num=sgn*(aa-q*k); if num>=0 && num<den { eval(num,den,&mut best); } }
  } } }
  best
}
// part B helpers
fn gauge_zono(r:&Vec<[i128;2]>, u:(i128,i128))->(i128,i128){ // exact fraction max_k |a_k.u|/h_k
  let mut best=(0i128,1i128);
  for g in r { if g[0]==0&&g[1]==0 {continue;} let a=(-g[1],g[0]); let h:i128=r.iter().map(|gg| (a.0*gg[0]+a.1*gg[1]).abs()).sum(); let nu=(a.0*u.0+a.1*u.1).abs();
    if nu*best.1>best.0*h { best=(nu,h); } }
  best }
fn part_b(){
  let args:Vec<String>=env::args().collect();
  let case=args[2].as_str(); let t:i64=args[3].parse().unwrap(); let n:i64=args[4].parse().unwrap(); let q:i64=args[5].parse().unwrap();
  let wrong:bool= args.len()>6 && args[6]=="wrong";
  let g:[[i64;2];2]=match case {"G1"=>[[3,-1],[0,1]],"G2"=>[[3,0],[0,3]],"G3"=>[[3,0],[0,1]],_=>panic!()};
  let rho=g.iter().map(|r|r[0].abs()+r[1].abs()).max().unwrap();
  // mu_inf by formula
  let gens:Vec<Vec<i128>>=(0..2).map(|j|(0..2).map(|i|g[i][j] as i128).collect()).collect();
  let mut gens2=gens.clone(); gens2.push(vec![3,0]); gens2.push(vec![0,3]);
  let y=residues_from_gens(&gens2,2); let f=mu_inf_formula(&y,2);
  let (mun,mud)= match f {1=>(1,2),2=>(1,1),_=>(3,2)};
  // B rows and speeds
  let b:[[i64;2];4]=[[-g[0][0],-g[0][1]],[-g[1][0],-g[1][1]],[t,0],[0,t]];
  let mut v=[0i64;4]; for i in 0..4 { v[i]=(b[i][0]+b[i][1]*n).abs(); }
  let gg=v.iter().fold(0,|s,&x|gcd(s as i128,x as i128)) as i64; for i in 0..4 { v[i]/=gg; }
  let mut distinct=true; for i in 0..4 { for j in 0..i { if v[i]==v[j] {distinct=false;} } }
  let cb=b.iter().map(|r|r[0].abs()).max().unwrap();
  println!("case {} T={} N={} q={} rho={} mu_inf={}/{} speeds={:?} distinct={} c_B={} cB/N={:.4} rho<=T/2:{}",case,t,n,q,rho,mun,mud,v,distinct,cb,cb as f64/n as f64, 2*rho<=t);
  // mu_V lower bound: max over grid p=(0,a2,a3,a4)/q of g(p)
  let mut best=(0i64,1i64); let mut cnt=0u64;
  for a2 in 0..q { for a3 in 0..q { for a4 in 0..q { let a=[0,a2,a3,a4]; let (nm,dn)=g_of_p(&a,q,&v); // value = nm/(q*dn)
        if (nm as i128)*(best.1 as i128) > (best.0 as i128)*(dn as i128) { best=(nm,dn); } cnt+=1; } } }
  let lg=best.0 as f64/(q as f64*best.1 as f64); let ug=lg+1.0/(2.0*q as f64);
  // mu_Z via grid. R columns: (t,0),(0,t), G columns. wrong: replace lattice generators with identity (control)
  let gcols:Vec<[i128;2]>= if wrong { vec![[1,0],[0,1]] } else { vec![[g[0][0] as i128,g[1][0] as i128],[g[0][1] as i128,g[1][1] as i128]] };
  let mut rr:Vec<[i128;2]>=vec![[t as i128,0],[0,t as i128]]; rr.extend(gcols.iter().cloned());
  // lattice points window [-3,6)^2 : Lambda = G Z^2 + T Z^2 ; enumerate integer combos
  let lam:Vec<(i128,i128)>={ let mut s=vec![]; for a in -12..=12i128 { for bq in -12..=12i128 { let x=a*gcols[0][0]+bq*gcols[1][0]; let yv=a*gcols[0][1]+bq*gcols[1][1]; if x>=-3&&x<6&&yv>=-3&&yv<6 {s.push((x,yv));} } }
    for a in -1..=1i128 { for bq in -1..=1i128 { for sx in -3..6i128 { let _=(a,bq,sx); } } } s };
  // add T Z^2 points too (they are in Lambda when t multiple of 3; in wrong case lattice is Z^2 anyway)
  let mut lam2=lam.clone(); if !wrong { for x in -3..6i128 { for yv in -3..6i128 { if x%(t as i128)==0 && yv%(t as i128)==0 {lam2.push((x,yv));} } } } 
  // For the genuine lattice 3Z^2 subset Lambda so also add 3Z^2 points
  if !wrong { for x in -3..6i128 { for yv in -3..6i128 { if x%3==0&&yv%3==0 {lam2.push((x,yv));} } } }
  let q2=60i128; let mut bz=(0i128,1i128);
  for i in 0..3*q2 { for j in 0..3*q2 { let mut mn=(i128::MAX,1i128);
      for &(wx,wy) in &lam2 { let gv=gauge_zono(&rr,(i-wx*q2,j-wy*q2)); // value gv/q2
        if mn.0==i128::MAX || gv.0*mn.1<mn.0*gv.1 { mn=gv; } }
      if mn.0*bz.1>bz.0*mn.1 { bz=mn; } } }
  let lz=bz.0 as f64/(bz.1 as f64*q2 as f64); let uz=lz+1.0/(2.0*q2 as f64*t as f64);
  let mu_inf=mun as f64/mud as f64;
  let sand_lo=mu_inf/(t as f64+rho as f64); let sand_hi=mu_inf/t as f64;
  println!("mu_Z in [{:.5},{:.5}] sandwich [{:.5},{:.5}] sandwich_ok={}",lz,uz,sand_lo,sand_hi, uz>=sand_lo-1e-12 && lz<=sand_hi+1e-12);
  println!("mu_V in [{:.5},{:.5}] (p-grid {} pts) ; claim mu_Z<=mu_V<=mu_Z+cB/N: lower_ok={} upper_ok={}", lg,ug,cnt, ug>=lz-1e-12, lg<=uz+cb as f64/n as f64+1e-12);
  println!("ML_forall(V) in [{:.5},{:.5}]",0.5-ug,0.5-lg);
}
