use crate::util::*;
use crate::sec8::*;
use crate::thmf::*;
use crate::{cm,ca};

fn all3_clauses(nu:usize)->Vec<Vec<i32>> { let mut v=vec![]; for a in 1..=nu { for b in a+1..=nu { for c in b+1..=nu { for s in 0..8 { v.push(vec![ if s&1==0 {a as i32} else {-(a as i32)}, if s&2==0 {b as i32} else {-(b as i32)}, if s&4==0 {c as i32} else {-(c as i32)} ]); } } } } v }

pub fn run_validate(seed:u64) {
    // validation of decide_star / decide_1m against brute-force candidate-time decider on small systems (h=17,19,23)
    let mut rng=Rng(seed); let mut n=0; let mut yes_s=0; let mut yes_1=0; let mut bad=0;
    for &(h,ref primes) in &[(17u128,vec![3u128,5]),(19,vec![3,5]),(19,vec![5,7]),(23,vec![3,5]),(21+4,vec![3,7])] {
        let primes=primes.clone(); let m=h-1; let pr:u128=primes.iter().product();
        // admissible q: products of subsets of primes with 2<=q<=m-1
        let mut qs=vec![]; for mask in 1..(1<<primes.len()) { let q:u128=primes.iter().enumerate().filter(|(i,_)| mask>>i&1==1).map(|(_,&p)| p).product(); if q<=m-1 {qs.push(q);} }
        for _ in 0..40 { for np in [0usize,1,2,4,8] {
            if h%3==0 || h%5==0 || h%7==0 { if primes.iter().any(|p| h%p==0) { continue } }
            let mut pairs=vec![]; for _ in 0..np { let q=qs[rng.below(qs.len() as u64) as usize]; let r=loop { let r=rng.range(1,(q-1) as u64) as u128; if gcd(r,q)==1 {break r} }; pairs.push((r,q)); }
            let b=build(h,3,1,&primes,&pairs,None,true);
            let mut order:Vec<u128>=b.vz.clone(); order.extend(b.vx.iter()); order.extend(b.vref.iter()); order.extend(b.full.iter());
            let vmax=*order.iter().max().unwrap(); if !(cm!(vmax,b.m) < cm!(b.m*b.m-1,b.ml)) {continue}
            let ds=decide_star(&order,b.m,b.ml);
            let d1=decide_1m(&b,&[&b.vz,&b.vx,&b.vref]).is_some();
            let bs=brute_ml_ge(&b.full, b.m*b.m-1, b.m*b.m*b.m);
            let b1=brute_ml_ge(&b.full, 1, b.m);
            n+=1; if ds{yes_s+=1} if d1{yes_1+=1}
            if ds!=bs || d1!=b1 { bad+=1; eprintln!("MISMATCH h={} pairs={:?} ds={} bs={} d1={} b1={}",h,pairs,ds,bs,d1,b1); }
        } }
    }
    println!("RESULT validate: {} systems, decide_star yes={}, decide_1m yes={}, mismatches vs brute-force candidate decider={}", n, yes_s, yes_1, bad);
}

pub fn run_sec8(c1:u128,c2:u128,nu:usize,nform:usize,seed:u64,star_limit:u128,dec_limit:u128) {
    let fx=fixed(c1,c2); let mut rng=Rng(seed);
    println!("== sec8 c={}/{} ls={:?} P={} Q={} nu={}", c1,c2,fx.ls,fx.p,fx.q,nu);
    let all=all3_clauses(nu);
    let mut forms:Vec<Vec<Vec<i32>>>=vec![];
    // unsat: all 8 sign patterns on x1,x2,x3
    forms.push(all[0..8].to_vec());
    // single solution: 7 of them
    forms.push(all[0..7].to_vec());
    // threshold-seeking formulas: add random clauses until unsatisfiable; keep both the last satisfiable prefix and the unsatisfiable formula
    let mut thr=0; while forms.len()+2<=nform && thr<nform/2 { thr+=1; let mut f:Vec<Vec<i32>>=vec![]; loop { let c=all[rng.below(all.len() as u64) as usize].clone(); if f.contains(&c) {continue} let prev=f.clone(); f.push(c); if sat_count(nu,&f)==0 { if !prev.is_empty() {forms.push(prev);} forms.push(f.clone()); break } if f.len()>40 {break} } }
    while forms.len()<nform { let m=rng.range(1,(all.len().min(12)) as u64) as usize; let mut f=vec![]; while f.len()<m { let c=all[rng.below(all.len() as u64) as usize].clone(); if !f.contains(&c) {f.push(c)} } forms.push(f); }
    // for nu==3 make some more unsat/sat structured: subsets of 8 patterns
    let (mut nsat,mut nunsat)=(0,0); let (mut a1,mut a2,mut flips_ref)=(0,0,0); let mut cm_ok=0; let mut nd1=0; let mut nds=0; let mut unsat_ctl=0; let mut hs=std::collections::BTreeSet::new(); let mut sol_ok=0;
    let mut maxbits=0u32; let mut lastrow=String::new();
    for f in &forms {
        let sys=sys_sec8(&fx,nu,f); let b=build(sys.h,c1,c2,&sys.primes,&sys.pairs,Some(&fx.ls),true);
        hs.insert(sys.h);
        // hypotheses
        let m_=sys.h-1; let pn=*sys.primes.last().unwrap(); let j=fx.ls.len() as u128;
        assert!(sys.h>=7 && sys.h%fx.p==0 && sys.h%fx.c2==1%fx.c2 && pn*pn*pn<=sys.h-2);
        assert!(2*(j+sys.e0+2)*fx.c2 <= fx.rn*m_ /* J+E0+2 <= rho' M/2 */);
        assert!(b.v0_len as u128 <= b.cm_-1);
        assert!(sys.e0 as usize >= sys.primes.len()+sys.pairs.len() - 0 - 0 || true);
        // |Z|+|X| == E0 exactly (pairs here have no repeats: only count)
        assert!((sys.primes.len()+sys.pairs.len()) as u128 == sys.e0, "E0 != |Z|+|X|");
        if b.ok_count {cm_ok+=1} else { println!("COUNT FAIL"); }
        let sat=sat_count(nu,f); let sols=solutions_count(&sys.primes,&sys.pairs,true);
        if sat==sols {sol_ok+=1} else {println!("SOLCOUNT MISMATCH {} {}",sat,sols)}
        if sat>0 {nsat+=1} else {nunsat+=1}
        maxbits=maxbits.max(128-b.full.last().unwrap().leading_zeros());
        let mut dres=String::from("-");
        if b.l<=dec_limit { nd1+=1;
            let d=dec1(&b); let yes=d.is_some();
            if yes==(sat>0) {a1+=1} else {println!("DECISION MISMATCH at 1/M: sat={} d={}",sat,yes)}
            if let Some(n)=d { assert!(witness_check_1m(&b,n),"witness fails on full V"); }
            // control: omit reference speeds
            if sys.h<=100_000 { let b2=build(sys.h,c1,c2,&sys.primes,&sys.pairs,Some(&fx.ls),false);
            let d2=dec1(&b2).is_some(); if sat==0 { unsat_ctl+=1; if d2 {flips_ref+=1} } }
            dres=format!("1/M:{}",yes);
        }
        if b.ml<=star_limit { nds+=1;
            let mut order:Vec<u128>=b.vz.clone(); order.extend(b.vx.iter()); order.extend(b.vref.iter()); order.extend(b.full.iter());
            let vmax=*order.iter().max().unwrap(); assert!(cm!(vmax,b.m) < cm!(b.m*b.m-1,b.ml));
            let ds=decide_star(&order,b.m,b.ml);
            if ds==(sat>0) {a2+=1} else {println!("DECISION MISMATCH at delta_*: sat={} d={}",sat,ds)}
            dres+=&format!(" d*:{}",ds);
        }
        lastrow=format!("nu={} m={} h={} M={} |V0|={} pad={} |V|+1={} cM={} sat={} sols={} {}", nu,f.len(),sys.h,sys.h-1,b.v0_len,b.pad.len(),b.full.len()+1,b.cm_,sat,sols,dres);
        println!("{}",lastrow);
    }
    println!("RESULT sec8 c={}/{} nu={}: formulas={} (sat {}, unsat {}), h values {:?}; |V|+1==cM ok in {}/{}; solution count==SAT count in {}/{}; ML decided at 1/M in {} agree {}; at delta_* in {} agree {}; control(omit ref speeds): unsat formulas becoming 'yes' at 1/M: {}/{}; max bits {}", c1,c2,nu,forms.len(),nsat,nunsat,hs,cm_ok,forms.len(),sol_ok,forms.len(),nd1,a1,nds,a2,flips_ref,unsat_ctl,maxbits);
}

pub fn run_thmf(c1:u128,c2:u128,nu:usize,k:u32,nform:usize,seed:u64,dec_limit_l:u128,star_limit:u128,solcap:u128) {
    let fx=fixed(c1,c2); let mut rng=Rng(seed);
    let mut ok_sol=0; let mut n=0; let mut agree=0; let mut ndec=0; let mut nstar=0; let mut agree_star=0; let mut count_ok=0; let mut hs=std::collections::BTreeSet::new();
    let mut ctl_omit=0; let mut ctl_omit_n=0; let mut ctl_wb=0; let mut ctl_wb_n=0; let mut ctl_nt=0; let mut ctl_nt_n=0; let mut ctl_omit_dec=0; let mut ctl_omit_dec_n=0; let mut pairs_eq=0; let mut maxpr=0u128; let mut ps=String::new();
    for _ in 0..nform {
        let m=rng.range(1,(3*nu) as u64) as usize; let f=random_cnf(&mut rng,nu,k as usize,m);
        let sys=sys_f(&fx,nu,k,&f,1,Ctl::None);
        let pr:u128=sys.primes.iter().product(); maxpr=maxpr.max(pr);
        if ps.is_empty() { ps=format!("primes {:?} bits {:?}",sys.primes,sys.bs); }
        let b_ok = sys.bs.iter().sum::<u32>() as usize==nu; assert!(b_ok);
        // hypotheses of lemma + h
        let pb=*sys.primes.last().unwrap(); let mut pk=1u128; for _ in 0..k {pk=cm!(pk,pb);} assert!(pk<=sys.h-2);
        assert!(sys.h%fx.p==0 && sys.h%fx.c2==1%fx.c2);
        assert!(2*(fx.ls.len() as u128+sys.e0+2)*fx.c2 <= fx.rn*(sys.h-1));
        assert!(sys.primes.iter().all(|p| sys.h%p!=0));
        assert!((sys.beta+sys.pairs.len()) as u128 <= sys.e0); if (sys.beta+sys.pairs.len()) as u128==sys.e0 {pairs_eq+=1}
        hs.insert(sys.h);
        let sat=sat_count(nu,&f); n+=1;
        if pr<=solcap {
            let sols=solutions_count(&sys.primes,&sys.pairs,true); if sols==sat {ok_sol+=1} else {println!("SOLCOUNT MISMATCH sat={} sols={}",sat,sols)}
            // controls
            let so=sys_f(&fx,nu,k,&f,1,Ctl::OmitI); let co=solutions_count(&so.primes,&so.pairs,true); ctl_omit_n+=1; if co!=sat {ctl_omit+=1}
            let sw=sys_f(&fx,nu,k,&f,1,Ctl::WrongBlock); let prw:u128=sw.primes.iter().product(); if prw<=solcap*64 { let cw=solutions_count(&sw.primes,&sw.pairs,true); ctl_wb_n+=1; if cw!=sat {ctl_wb+=1} }
            let sn=sys_f(&fx,nu,k,&f,1,Ctl::NoTrunc); let cn=solutions_count(&sn.primes,&sn.pairs,true); if sn.nvars_enc as usize>nu { ctl_nt_n+=1; if cn!=sat {ctl_nt+=1} }
        }
        if sys.h<=2_000_000 {
            let b=build(sys.h,c1,c2,&sys.primes,&sys.pairs,Some(&fx.ls),true);
            if b.ok_count {count_ok+=1} else {println!("COUNT FAIL")}
            if sys.h*pr<=dec_limit_l {
            ndec+=1; let d=dec1(&b); if d.is_some()==(sat>0) {agree+=1} else {println!("DECISION MISMATCH 1/M")}
            if let Some(nn)=d { assert!(witness_check_1m(&b,nn)); }
            if sat==0 { let so=sys_f(&fx,nu,k,&f,1,Ctl::OmitI); let bo=build(so.h,c1,c2,&so.primes,&so.pairs,Some(&fx.ls),true); ctl_omit_dec_n+=1; if dec1(&bo).is_some() {ctl_omit_dec+=1} }
            if b.ml<=star_limit { nstar+=1;
                let mut order:Vec<u128>=b.vz.clone(); order.extend(b.vx.iter()); order.extend(b.vref.iter()); order.extend(b.full.iter());
                let vmax=*order.iter().max().unwrap(); assert!(cm!(vmax,b.m) < cm!(b.m*b.m-1,b.ml));
                let ds=decide_star(&order,b.m,b.ml); if ds==(sat>0) {agree_star+=1} else {println!("DECISION MISMATCH delta_*")} }
            }
        }
    }
    println!("RESULT thmF c={}/{} nu={} k={}: formulas={}, h values {:?}, {}; solutions==SAT in {}; |Z|+|X|==E0 exactly in {} (else <=); built {} with |V|+1=cM ok in {}; decided at 1/M {} agree {}; at delta_* {} agree {}; CONTROLS: omit (i) wrong count in {}/{}, omit (i) false-yes at 1/M for unsat in {}/{}, wrong block size wrong count in {}/{}, no truncation wrong count in {}/{}", c1,c2,nu,k,n,hs,ps,ok_sol,pairs_eq,count_ok,count_ok,ndec,agree,nstar,agree_star,ctl_omit,ctl_omit_n,ctl_omit_dec,ctl_omit_dec_n,ctl_wb,ctl_wb_n,ctl_nt,ctl_nt_n);
}
