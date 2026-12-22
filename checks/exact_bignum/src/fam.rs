// exact bignum decider: two-parameter families { c_i*a + d_i*b }. For all coprime 1 <= a, b <= B (a != b, distinct positive speeds):
// exact ML (max over t = k/d, d <= 2*max speed), compared with 1/n.
use std::env;
fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }
fn ml(v: &[u64]) -> (u64, u64) {
    let mx = *v.iter().max().unwrap();
    let (mut bn, mut bd) = (0u64, 1u64);
    for d in 2..=2 * mx { for k in 1..=d / 2 {
        let mut mn = d; for &x in v { let r = (k * x) % d; let y = r.min(d - r); if y < mn { mn = y; if mn * bd <= bn * d { break; } } }
        if mn * bd > bn * d { bn = mn; bd = d; }
    } }
    let g = gcd(bn, bd); (bn / g, bd / g)
}
fn main() {
    let b: u64 = env::args().nth(1).unwrap().parse().unwrap();
    let fams: Vec<(&str, Vec<(u64, u64)>)> = vec![
        ("n=3 {a,b,a+b}", vec![(1, 0), (0, 1), (1, 1)]),
        ("n=4 {a,b,a+b,a+2b}", vec![(1, 0), (0, 1), (1, 1), (1, 2)]),
        ("n=6 {a,b,a+b,a+2b,a+3b,2a+3b}", vec![(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 3)]),
        ("control n=5 {a,b,a+b,a+2b,a+3b}", vec![(1, 0), (0, 1), (1, 1), (1, 2), (1, 3)]),
        ("control n=4 {a,b,a+b,2a+b}... same as a<->b of the n=4 family", vec![(1, 0), (0, 1), (1, 1), (2, 1)]),
        ("control n=5 {a,b,a+b,a+2b,2a+3b}", vec![(1, 0), (0, 1), (1, 1), (1, 2), (2, 3)]),
        ("control n=6 {a,b,a+b,a+2b,2a+3b,3a+5b}", vec![(1, 0), (0, 1), (1, 1), (1, 2), (2, 3), (3, 5)]),
    ];
    for (name, f) in fams.iter() {
        let n = f.len() as u64;
        let (mut tot, mut lt, mut eq, mut gt) = (0u64, 0u64, 0u64, 0u64);
        let mut worst = (0u64, 1u64, 0u64, 0u64);
        for a in 1..=b { for bb in 1..=b { if a == bb || gcd(a, bb) != 1 { continue; }
            let mut v: Vec<u64> = f.iter().map(|(c, d)| c * a + d * bb).collect(); v.sort(); v.dedup();
            if v.len() as u64 != n { continue; }
            let (mn, md) = ml(&v); tot += 1;
            if mn * n < md { lt += 1; } else if mn * n == md { eq += 1; } else { gt += 1; }
            if mn * worst.1 > worst.0 * md { worst = (mn, md, a, bb); }
        } }
        println!("FAM {} | pairs (a,b) <= {}: {} | ML < 1/n: {} | ML = 1/n: {} | ML > 1/n: {} | largest ML {}/{} at (a,b)=({},{})", name, b, tot, lt, eq, gt, worst.0, worst.1, worst.2, worst.3);
    }
}
