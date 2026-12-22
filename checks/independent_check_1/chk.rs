// independent check 1 own checker: exact decider, reduction generator, lemma grid tester, gap generator. i128, every op checked.
use std::env;
fn cm(a:i128,b:i128)->i128{ a.checked_mul(b).expect("OVERFLOW mul") }
fn ca(a:i128,b:i128)->i128{ a.checked_add(b).expect("OVERFLOW add") }
fn cs(a:i128,b:i128)->i128{ a.checked_sub(b).expect("OVERFLOW sub") }
fn gcd(a:i128,b:i128)->i128{ let (mut a,mut b)=(a.abs(),b.abs()); while b!=0{let t=a%b;a=b;b=t;} a }
fn lcm(a:i128,b:i128)->i128{ cm(a/gcd(a,b),b) }
fn pw(b:i128,e:u32)->i128{ let mut r=1i128; for _ in 0..e { r=cm(r,b);} r }
fn fact(m:i128)->i128{ let mut r=1; for i in 1..=m { r=cm(r,i);} r }

// ---- rational with checked ops (for gap fact audit)
#[derive(Clone,Copy,Debug)]
struct Q{n:i128,d:i128}
fn q(n:i128,d:i128)->Q{ assert!(d!=0); let g=gcd(n,d).max(1); let (mut n,mut d)=(n/g,d/g); if d<0{n=-n;d=-d;} Q{n,d} }
fn qadd(a:Q,b:Q)->Q{ q(ca(cm(a.n,b.d),cm(b.n,a.d)),cm(a.d,b.d)) }
fn qsub(a:Q,b:Q)->Q{ q(cs(cm(a.n,b.d),cm(b.n,a.d)),cm(a.d,b.d)) }
fn qmul(a:Q,b:Q)->Q{ q(cm(a.n,b.n),cm(a.d,b.d)) }
fn qdiv(a:Q,b:Q)->Q{ q(cm(a.n,b.d),cm(a.d,b.n)) }
fn qlt(a:Q,b:Q)->bool{ cm(a.n,b.d)<cm(b.n,a.d) }
fn qle(a:Q,b:Q)->bool{ cm(a.n,b.d)<=cm(b.n,a.d) }
fn qi(n:i128)->Q{ Q{n,d:1} }
fn qceil(a:Q)->i128{ -((-a.n).div_euclid(a.d)) }

// ---- decider: least t with all ||t v|| >= delta (closed) or right-neighbourhood in strict set (strict).
// delta=a/b. returns (answer, steps) ; steps cap -> None
fn decide(vs:&Vec<i128>, a:i128, b:i128, strict:bool, cap:u64)->(Option<bool>,u64){
    let mut n:i128=0; let mut d:i128=1; let mut steps:u64=0;
    loop{
        let mut changed=false;
        for &v in vs.iter(){
            let nv=cm(n,v); let fl=nv.div_euclid(d); let r=nv.rem_euclid(d);
            let rb=cm(r,b);
            let low = rb < cm(a,d);
            let t2=cm(cs(b,a),d);
            let hi = if strict { rb>=t2 } else { rb>t2 };
            if low||hi {
                let f2 = if low {fl} else {ca(fl,1)};
                let nn=ca(cm(f2,b),a); let dd=cm(b,v);
                n=nn; d=dd; steps+=1; changed=true;
                if d>1_000_000_000_000_000_000i128 { let g=gcd(n,d); n/=g; d/=g; }
                if n>d { return (Some(false),steps); }
                if steps>cap { return (None,steps); }
            }
        }
        if !changed { return (Some(true),steps); }
    }
}

fn partition(av:&Vec<i128>)->bool{
    let m=av.len(); for mask in 0..(1u32<<m){ let mut s=0i128; for i in 0..m{ if mask>>i&1==1 {s+=av[i]} else {s-=av[i]} } if s==0 {return true;} } false
}

struct Red{ vs:Vec<i128>, vs_nosum:Vec<i128>, k:i128, t:i128, ks:Vec<u32>, ku:u32, k0:u32, kappa:i128, maxv:i128, m_max:i128 }

fn block(c:i128,k:u32,kk:i128,g:i128,out:&mut Vec<i128>){
    for j in 1..=kk { for i in 0..=k { out.push(cm(cm(c,j),pw(g,i))); } }
}
// delta=a/b ; tmode 0: T=A+q, 1: T=q(A+1)
fn gen(a:i128,b:i128,tmode:u8,av:&Vec<i128>)->Red{
    let mut kk = (b+a-1)/a - 2; if let Ok(f)=std::env::var("FORCEK"){ kk=f.parse().unwrap(); } assert!(kk>=1,"delta>=1/2");
    let mm=kk+1; let g=kk+2;
    // eps=1/M - a/b = (b - a M)/(M b)
    let en=cs(b,cm(a,mm)); let ed=cm(mm,b); let gg=gcd(en,ed); let (p,qq)=(en/gg,ed/gg);
    if std::env::var("FORCEK").is_err() { assert!(p>0 && cm(p,cm(mm,mm+1))<=qq, "eps out of (E') range"); } assert!(p>0);
    let am:i128=av.iter().sum(); let m=av.len() as i128;
    let t = if tmode==0 {ca(am,qq)} else {cm(qq,ca(am,1))};
    let kappa=cm(cm(cm(2,kk),cm(g,mm)),fact(m));
    let mi:Vec<i128>=(1..=m).map(|i| ca(cm(t,cm(kappa,i)),1)).collect();
    let mut l=1i128; for &x in &mi { l=cm(l,x); }
    let ci:Vec<i128>=mi.iter().map(|&x| cm(mm,l/x)).collect();
    let mut u=l; for i in 0..av.len(){ let beta=cm(av[i],cm(kappa,(i+1) as i128)); u=ca(u,cm(beta,ci[i])); }
    let m_max=*mi.last().unwrap();
    // k_i: q g^k <= p M m_i < q g^{k+1}
    let mut ks=vec![]; for &x in &mi { let pm=cm(p,cm(mm,x)); let mut k=0u32; while cm(qq,pw(g,k+1))<=pm { k+=1; } assert!(cm(qq,pw(g,k))<=pm); ks.push(k); }
    // k_u least k with 2 M T p <= q g^k
    let need=cm(cm(2,mm),cm(t,p)); let mut ku=0u32; while cm(qq,pw(g,ku))<need { ku+=1; }
    // k_0 least k with p*p*K*M^3*m_max < q g^k
    let need0=cm(cm(p,p),cm(cm(kk,pw(mm,3)),m_max)); let mut k0=0u32; while cm(qq,pw(g,k0))<=need0 { k0+=1; }
    let mut vs=vec![]; block(l,k0,kk,g,&mut vs);
    for i in 0..mi.len(){ block(ci[i],ks[i],kk,g,&mut vs); }
    let ns=vs.clone();
    block(u,ku,kk,g,&mut vs);
    let mut v2=vs.clone(); v2.sort(); v2.dedup(); v2.reverse();
    let mut n2=ns; n2.sort(); n2.dedup(); n2.reverse();
    let mut v2=v2; let mut n2=n2;
    if let Ok(pd)=std::env::var("PAD"){ let cnt:usize=pd.parse().unwrap(); let mx=v2[0]; let mut w=mx+1; let mut got=0; while got<cnt { if gcd(w,mm)==1 { v2.push(cm(l,w)); n2.push(cm(l,w)); got+=1; } w+=1; } v2.sort(); v2.dedup(); v2.reverse(); n2.sort(); n2.dedup(); n2.reverse(); }
    let maxv=v2[0];
    Red{vs:v2,vs_nosum:n2,k:kk,t,ks,ku,k0,kappa,maxv,m_max}
}

fn run_red(a:i128,b:i128,tmode:u8,av:Vec<i128>,cap:u64){
    let r=gen(a,b,tmode,&av);
    let truth=partition(&av);
    let (c,sc)=decide(&r.vs,a,b,false,cap);
    let (s,ss)=decide(&r.vs,a,b,true,cap);
    let (ns,sn)=decide(&r.vs_nosum,a,b,false,cap);
    let ok_c = c.map(|x| x==truth); let ok_s = s.map(|x| x==truth);
    println!("INST delta={}/{} K={} Tmode={} T={} a={:?} n={} maxv={:.3e} depths ks={:?} ku={} k0={} | truth={} closed={:?}({}) strict={:?}({}) nosum={:?}({}) | closed_ok={:?} strict_ok={:?} nosum_yes={:?}",
        a,b,r.k,tmode,r.t,av,r.vs.len(),r.maxv as f64,r.ks,r.ku,r.k0,truth,c,sc,s,ss,ns,sn,ok_c,ok_s,ns.map(|x| x==true));
}

// ---- block / chain lemma on complete grid
fn inv_mod(a:i128,m:i128)->i128{ for x in 1..m { if (a*x)%m==1%m {return x;} } panic!() }
fn lemma(kmax:i128,depthmax:u32,cap:i128,ratios:&Vec<(i128,i128)>){
    for kk in 1..=kmax {
        let mm=kk+1; let g=kk+2;
        for &(rn,rd) in ratios {
            // eps = rn/(rd M (M+1))
            let en=rn; let ed=cm(rd,cm(mm,mm+1)); let gg=gcd(en,ed); let (p,qq)=(en/gg,ed/gg);
            let a_num=cs(cm(rd,mm+1),rn); let b_den=cm(rd,cm(mm,mm+1)); // delta = a_num/b_den
            if a_num<=0 {continue;}
            let gg=gcd(a_num,b_den); let (da,db)=(a_num/gg,b_den/gg);
            let inhyp = rn<=rd; let exc = cm(da,mm+1)==db;
            let mut l1=1i128; for j in 1..=kk { l1=lcm(l1,j); }
            let mut d0=lcm(lcm(cm(db,l1),cm(cm(qq,mm),l1)),mm+1); d0=cm(d0,2);
            for k in 0..=depthmax {
                let dgrid=cm(d0,pw(g,k)); if dgrid>cap { println!("SKIP K={} eps={}/{} depth={} grid={}",kk,rn,rd,k,dgrid); continue; }
                let us:Vec<i128>=(1..=kk).filter(|&a| gcd(a,mm)==1).collect();
                let mut bad=0u64; let mut bad_swap=0u64; let mut bad_noE=0u64; let mut cnt=0u64;
                for n in 0..dgrid {
                    // true membership
                    let mut tru=true;
                    'o: for j in 1..=kk { let mut gi=1i128; for _i in 0..=k {
                        let r=cm(cm(j,gi),n).rem_euclid(dgrid);
                        if !(cm(r,db)>=cm(da,dgrid) && cm(cs(dgrid,r),db)>=cm(da,dgrid)) { tru=false; break 'o; }
                        gi=cm(gi,g); } }
                    // predicted
                    let mut pred=false; let mut pred_swap=false;
                    let gk=pw(g,k);
                    for &a in &us {
                        let j1=inv_mod(a,mm); let j2=mm-j1;
                        let theta=(cm(n,mm)-cm(a,dgrid)).rem_euclid(cm(dgrid,mm)); let th= if theta*2>cm(dgrid,mm) {theta-cm(dgrid,mm)} else {theta};
                        // th/(D M)
                        let dm=cm(dgrid,mm);
                        let lo_ok = |jj:i128,jh:i128| -> bool { th>=0 && cm(cm(th,qq),cm(jh,gk))<=cm(p,dm) || th<0 && cm(cm(-th,qq),cm(jj,gk))<=cm(p,dm) };
                        // th>=0 : th <= eps/(j2 g^k) ; th<0 : -th <= eps/(j1 g^k)
                        let ok= lo_ok(j1,j2); let ok_sw=lo_ok(j2,j1);
                        if ok {pred=true;} if ok_sw {pred_swap=true;}
                    }
                    let mut e_ok=false;
                    if k==0 && exc { if cm(n,mm+1)%dgrid==0 { let c=(cm(n,mm+1)/dgrid)%(mm+1); if gcd(c,mm+1)==1 {e_ok=true;} } }
                    let p_full=pred||e_ok;
                    if tru!=p_full {bad+=1;}
                    if tru!=(pred_swap||e_ok) {bad_swap+=1;}
                    if tru!=pred {bad_noE+=1;}
                    cnt+=1;
                }
                println!("LEMMA K={} delta={}/{} eps={}/{} (ratio {}/{}) inhyp={} exc={} depth={} grid={} mismatches={} | ctrl_swap_j1j2_mism={} ctrl_noE_mism={}",kk,da,db,p,qq,rn,rd,inhyp,exc,k,cnt,bad,bad_swap,bad_noE);
            }
        }
    }
}

// ---- gap construction with test kappa; asserts facts G0-G3 exactly
fn run_gap(kk:i128,da:i128,db:i128,dpa:i128,dpb:i128,kappa:i128,av:Vec<i128>,cap:u64){
    let mm=kk+1; let g=kk+2;
    let eps=qsub(q(1,mm),q(da,db)); let epsp=qsub(q(1,mm),q(dpa,dpb));
    let lam=qdiv(epsp,eps);
    assert!(qle(qi(1),lam)&&qlt(lam,qi(g)),"lambda range");
    if kk>=2 { assert!(qle(epsp,q(1,cm(mm,mm+1))),"eps' range"); } else { assert!(qlt(epsp,q(1,4))); }
    let am:i128=av.iter().sum(); let m=av.len() as i128;
    let qq=eps.d; let t=ca(am,qq);
    assert!(kappa%mm==0 && kappa>=cm(cm(2,g),cm(g,kk)),"kappa test hyp");
    let r0=qdiv(qmul(qi(2),qmul(lam,qi(m))),qsub(qi(g),lam));
    let eta=|k:u32|->Q{ qdiv(eps,qi(pw(g,k))) };
    let rk=|k:u32|->Q{ qdiv(qi(pw(g,k)),qmul(qmul(eps,qi(mm)),qi(cm(t,kappa)))) };
    let mut ks=1u32; while qlt(rk(ks),r0) { ks+=1; }
    let r=rk(ks);
    let si:Vec<i128>=(0..m).map(|i| ca(qceil(r),i)).collect();
    let mi:Vec<i128>=si.iter().map(|&s| ca(cm(t,cm(kappa,s)),1)).collect();
    for i in 0..mi.len(){ for j in 0..i { assert!(gcd(mi[i],mi[j])==1,"moduli not coprime"); } }
    let mut l=1i128; for &x in &mi { l=cm(l,x); }
    let ci:Vec<i128>=mi.iter().map(|&x| cm(mm,l/x)).collect();
    let beta:Vec<i128>=(0..av.len()).map(|i| cm(av[i],cm(kappa,si[i]))).collect();
    let mut u=l; for i in 0..av.len(){ u=ca(u,cm(beta[i],ci[i])); }
    // ku least k with lam*eta(k) <= 1/(2MT)
    let mut ku=0u32; while !qle(qmul(lam,eta(ku)),q(1,cm(cm(2,mm),t))) { ku+=1; }
    let thr=qmul(qi(1),q(1,cm(cm(6,cm(mm,mm+1)),t))); let thr2=qdiv(qsub(qi(g),lam),qi(cm(4,cm(kk,cm(mm,mm)))));
    let thr_min= if qlt(thr,thr2){thr}else{thr2};
    let mut k0=0u32; while !qlt(qmul(lam,eta(k0)),thr_min) { k0+=1; }
    // facts
    let etas=eta(ks); let etau=eta(ku); let eta0=eta(k0);
    for i in 0..mi.len(){
        let w=qmul(qmul(etas,qi(mm)),qi(mi[i]));
        assert!(qle(qi(1),w),"G2a");
        let lhs=qadd(qmul(lam,w),qmul(qmul(lam,eta0),qi(cm(kk,cm(mm,mm)))));
        assert!(qlt(lhs,qi(g)),"G2b");
    }
    let mut e1=qi(0); let mut sb=qi(0);
    for i in 0..av.len(){ e1=qadd(e1,q(av[i],cm(cm(mm,t),mi[i]))); sb=qadd(sb,q(beta[i],mi[i])); }
    let e0=qmul(qmul(lam,eta0),qadd(qi(1),qmul(qi(mm),sb)));
    assert!(qle(qmul(qi(kk),e1),etau),"G3a");
    let lhs=qadd(qadd(qmul(lam,etau),e1),e0);
    assert!(qlt(lhs,q(1,cm(mm,t))),"G3b");
    let g3b=qmul(lhs,qi(cm(mm,t)));
    // build V
    let mut vs=vec![]; block(l,k0,kk,g,&mut vs); for i in 0..mi.len(){ block(ci[i],ks,kk,g,&mut vs); }
    let ns=vs.clone(); block(u,ku,kk,g,&mut vs);
    vs.sort(); vs.dedup(); vs.reverse(); let mut ns=ns; ns.sort(); ns.dedup(); ns.reverse();
    let truth=partition(&av);
    let (c1,s1)=decide(&vs,da,db,false,cap);
    let (c1s,_)=decide(&vs,da,db,true,cap);
    let (c2,s2)=decide(&vs,dpa,dpb,false,cap);
    let (cn,_)=decide(&ns,dpa,dpb,false,cap);
    let ok = if truth { c1==Some(true) } else { c2==Some(false) };
    println!("GAP K={} delta={}/{} delta'={}/{} lambda={}/{} kappa={} a={:?} k*={} ku={} k0={} s={:?} n={} maxv={:.3e} G3b_ratio={:.4} | truth={} closed@delta={:?}({}) strict@delta={:?} closed@delta'={:?}({}) nosum@delta'={:?} | THEOREM_OK={}",
        kk,da,db,dpa,dpb,lam.n,lam.d,kappa,av,ks,ku,k0,si,vs.len(),vs[0] as f64,g3b.n as f64/g3b.d as f64,truth,c1,s1,c1s,c2,s2,cn,ok);
}

fn main(){
    let a:Vec<String>=env::args().collect();
    let p=|i:usize|->i128{ a[i].parse().unwrap() };
    match a[1].as_str(){
        "red"=>{ // red da db tmode cap a1 a2 ...
            let av:Vec<i128>=a[6..].iter().map(|s| s.parse().unwrap()).collect();
            run_red(p(2),p(3),p(4) as u8,av,p(5) as u64);
        }
        "gap"=>{ // gap K da db dpa dpb kappa cap a...
            let av:Vec<i128>=a[9..].iter().map(|s| s.parse().unwrap()).collect();
            run_gap(p(2),p(3),p(4),p(5),p(6),p(7),av,p(8) as u64);
        }
        "lemma"=>{ // lemma kmax depthmax cap
            let ratios=vec![(1,1),(9,10),(2,3),(1,2),(1,7),(11,10),(3,2)];
            lemma(p(2),p(3) as u32,p(4),&ratios);
        }
        _=>panic!("mode")
    }
}
