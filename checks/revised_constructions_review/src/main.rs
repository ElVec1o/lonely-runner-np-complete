mod util; mod depths; mod sec8; mod thmf; mod runs; mod sizes;
use util::*;
fn main() {
    let a:Vec<String>=std::env::args().collect();
    let mode=a.get(1).map(|s| s.as_str()).unwrap_or("");
    let u=|i:usize|->u128 { a[i].parse().unwrap() };
    match mode {
        "depths" => depths::run_depths(20261222),
        "gap" => depths::run_gap(20261223),
        "validate" => runs::run_validate(20261224),
        "sec8" => runs::run_sec8(u(2),u(3),u(4) as usize,u(5) as usize,20261225+u(4) as u64,u(6),u(7)),
        "thmf" => runs::run_thmf(u(2),u(3),u(4) as usize,u(5) as u32,u(6) as usize,20261226+u(4) as u64,u(7),u(8),u(9)),
        "primes" => sizes::run_primes(),
        "sizes" => {
            let sv=sieve(40_000_000);
            let cs:Vec<(u64,u64)>=vec![(2,1),(3,2),(5,2),(5,4),(4,3),(5,3),(3,1),(11,10)];
            for &(c1,c2) in &cs { let fb=sizes::fixed_big(c1,c2);
              println!("c={}/{} J={} ls_last={} P_bits={} Q_bits={}",c1,c2,fb.ls.len(),fb.ls.last().unwrap(),fb.p.bits(),fb.q.bits());
              // dense small nu, all
              for nu in 1u64..=400 { for k in 1u64..=3 { sizes::size_f(&fb,c1,c2,nu,k,&sv,false); } }
              for nu in 1u64..=400 { let ms=[1u128,nu as u128,(nu as u128).pow(3), 8*(nu as u128)*(nu as u128).saturating_sub(1)*(nu as u128).saturating_sub(2)/6+1]; for &m in &ms { sizes::size_s8(&fb,c1,c2,nu,m,&sv); } }
              println!("  dense nu<=400, k<=3 (F) and 4 clause counts (S8): all asserts passed");
              for &nu in &[500u64,1000,2000,5000,10_000,50_000,100_000,500_000,1_000_000] {
                for &k in &[1u64,2,3] { if c1==5&&c2==4 && k==3 && nu>100_000 {continue}
                  let want = nu<=1_000_000 && (c1,c2)==(2,1) && k==3 || nu<=100_000 && k==3 && (c1,c2)==(3,2);
                  let r=sizes::size_f(&fb,c1,c2,nu,k,&sv,want);
                  println!("  F k={} nu={:>8} beta={:>6} p_beta={:>8} a={:>2} e={:>3} bits(h)={:>4} bits(prod p)={:>8} (nu+2a+ceil(nu/b*)={}) approx B={} per-mille-of-nu(B)={}", k,nu,r.beta,r.pbeta,r.a,r.e,r.bits_h,r.bits_pr,r.bound_bits,r.bits_tot, if want {r.bits_tot*1000/nu} else {0}); }
                let r=sizes::size_s8(&fb,c1,c2,nu,(nu as u128).pow(3),&sv);
                println!("  S8 m=nu^3 nu={:>8} p_nu={:>9} e={:>3} bits(h)={}",nu,r.pbeta,r.e,r.bits_h);
              }
            }
            println!("RESULT sizes: all asserts passed");
        }
        _ => eprintln!("unknown mode"),
    }
}
