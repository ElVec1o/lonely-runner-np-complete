use crate::util::*;
use crate::sec8::*;
use crate::{cm,ca};

#[derive(Clone,Copy,PartialEq)]
pub enum Ctl { None, OmitI, WrongBlock, NoTrunc }

pub struct FSys { pub primes:Vec<u128>, pub bs:Vec<u32>, pub pairs:Vec<(u128,u128)>, pub pairs_i:usize, pub e0:u128, pub x0:u128, pub h:u128, pub nvars_enc:u32, pub beta:usize }

pub fn sys_f(fx:&Fixed, nu:usize, k:u32, clauses:&[Vec<i32>], hmin:u128, ctl:Ctl)->FSys {
    let lj=*fx.ls.last().unwrap(); let n0=(nu as u128).max(lj);
    let sv=sieve((8*n0+10000) as usize);
    let mut primes=vec![]; let mut bs:Vec<u32>=vec![]; let mut sum=0u32;
    for &p in sv.iter().filter(|&&p| (p as u128)>n0) { let p=p as u128; let fl=floor_log2(p);
        primes.push(p); bs.push(fl); sum+=fl; if sum as usize>=nu {break} }
    assert!(sum as usize>=nu);
    let beta=primes.len(); let before:u32=bs[..beta-1].iter().sum(); let last=nu as u32 - before; assert!(last>=1 && last<=bs[beta-1]);
    bs[beta-1]=last;
    if ctl==Ctl::NoTrunc { bs[beta-1]=floor_log2(primes[beta-1]); }
    if ctl==Ctl::WrongBlock { for i in 0..beta { bs[i]=floor_log2(primes[i])+1; } }
    let tot:u32=bs.iter().sum();
    for i in 0..beta { if ctl==Ctl::None { assert!((1u128<<bs[i])<primes[i]); } }
    // blocks: consecutive variables
    let mut off=vec![0usize; beta+1]; for i in 0..beta { off[i+1]=off[i]+bs[i] as usize; }
    let block_of=|v:usize|->Option<usize>{ (0..beta).find(|&i| v>=off[i] && v<off[i+1]) };
    let mut pairs=vec![]; let mut e0:u128=0;
    for i in 0..beta { e0+=primes[i].saturating_sub(1u128<<bs[i]); if ctl!=Ctl::OmitI { for r in ((1u128<<bs[i])+1)..primes[i] { pairs.push((r,primes[i])); } } }
    let pairs_i=pairs.len();
    for cl in clauses {
        let mut tb:Vec<usize>=vec![]; for &lit in cl { let v=(lit.abs()-1) as usize; if let Some(b)=block_of(v) { if !tb.contains(&b) {tb.push(b);} } }
        tb.sort(); let s:u32=tb.iter().map(|&b| bs[b]).sum(); e0+=1u128<<(s-cl.len() as u32);
        let q:u128=tb.iter().map(|&b| primes[b]).product();
        // enumerate assignments of the s variables of blocks in tb
        let vars:Vec<usize>=tb.iter().flat_map(|&b| off[b]..off[b+1]).collect();
        for mask in 0u64..(1u64<<s) {
            let val=|v:usize|->bool{ let idx=vars.iter().position(|&x| x==v).unwrap(); (mask>>idx)&1==1 };
            let allfalse=cl.iter().all(|&lit| { let v=(lit.abs()-1) as usize; if v>=nu {return true} let x=val(v); (lit>0 && !x) || (lit<0 && x) });
            if !allfalse {continue}
            let mut res=vec![]; for &b in &tb { let mut rho=1u128; for (u,v) in (off[b]..off[b+1]).enumerate() { if val(v) { rho+=1u128<<u; } } res.push((primes[b],rho)); }
            pairs.push((crt(&res),q));
        }
    }
    let pb=*primes.last().unwrap(); let mut pk=1u128; for _ in 0..k { pk=cm!(pk,pb);} 
    let j=fx.ls.len() as u128; let x0=ca!(pk,2).max(cm!(2*fx.c2,j+e0+2)+1).max(hmin);
    let mut h=1u128; while h<x0 { h=cm!(h,fx.q); }
    FSys{primes,bs,pairs,pairs_i,e0,x0,h,nvars_enc:tot,beta}
}

// count solutions by explicit residues; returns (solutions, k-sat count scaled)
pub fn random_cnf(rng:&mut Rng, nu:usize, k:usize, m:usize)->Vec<Vec<i32>> {
    let mut cls=vec![]; for _ in 0..m { let w=rng.range(1,(k.min(nu)) as u64) as usize; let mut vs:Vec<usize>=vec![]; while vs.len()<w { let v=rng.below(nu as u64) as usize; if !vs.contains(&v) {vs.push(v);} }
        cls.push(vs.into_iter().map(|v| if rng.below(2)==0 {(v+1) as i32} else {-((v+1) as i32)}).collect()); } cls }
