// exact bignum decider: exhaustive small-n spectrum table. For every n-subset V of [1,N] with gcd 1:
// ML(V) = max over t = k/d, d <= 2N (superset of the pair-sum denominators v_i+v_j, where the max is attained), exact integers.
// Bins: ML = 1/(n+1); (1/(n+1), 11/(10n)]; (.., 5/(4n)]; (.., 3/(2n)]; (.., 2/n].  Also flags ML < 1/(n+1) (must be 0).
use std::env;
fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }

fn exact_ml(v: &[u64], cand: &[(u64, u64)]) -> (u64, u64, u64, u64) {
    // returns (num, den, k, d) of the max of min ||k v/d|| over the candidate times k/d
    let (mut bn, mut bd, mut bk, mut bdd) = (0u64, 1u64, 0, 1);
    for &(k, d) in cand {
        let mut mn = d; for &x in v { let r = (k * x) % d; let y = r.min(d - r); if y < mn { mn = y; if mn * bd <= bn * d { break; } } }
        if mn * bd > bn * d { bn = mn; bd = d; bk = k; bdd = d; }
    }
    let g = gcd(bn, bd); (bn / g, bd / g, bk, bdd)
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let n: u64 = a[1].parse().unwrap(); let nn: u64 = a[2].parse().unwrap(); let plimit: usize = a[3].parse().unwrap();
    assert!(nn <= 63 && n <= nn);
    // thresholds c/n: (cnum, cden)
    let th: [(u64, u64); 4] = [(2, 1), (3, 2), (5, 4), (11, 10)];
    let mut cand: Vec<(u64, u64)> = Vec::new();
    for d in 2..=2 * nn { for k in 1..=d / 2 { if gcd(k, d) == 1 { cand.push((k, d)); } } }
    let mut lists: Vec<Vec<u64>> = Vec::new();
    for (cn, cd) in th.iter() {
        let mut l = Vec::new();
        for d in 2..=2 * nn { for k in 1..=d / 2 { if gcd(k, d) != 1 { continue; }
            let mut mask = 0u64;
            for v in 1..=nn { let r = (k * v) % d; let y = r.min(d - r); if y * cd * n <= cn * d { mask |= 1 << (v - 1); } }
            l.push(mask);
        } }
        l.sort_by_key(|m| m.count_ones()); l.dedup();
        lists.push(l);
    }
    let mut counts = [0u64; 5]; // tight, <=1.1, <=1.25, <=1.5, <=2 (disjoint bins)
    let mut below = 0u64; let mut total = 0u64; let mut prim = 0u64;
    let mut found: Vec<(u64, u64, Vec<u64>, u64, u64)> = Vec::new();
    let mut found15 = 0u64;
    let limit: u64 = 1u64 << nn;
    let mut s: u64 = (1u64 << n) - 1;
    'outer: while s < limit {
        total += 1;
        let pass = |l: &Vec<u64>| -> bool { for &m in l.iter() { if m & s == 0 { return false; } } true };
        if pass(&lists[0]) {
            let v: Vec<u64> = (0..nn).filter(|i| (s >> i) & 1 == 1).map(|i| i + 1).collect();
            let g = v.iter().fold(0, |x, &y| gcd(x, y));
            if g == 1 {
                prim += 1;
                if !pass(&lists[1]) { counts[4] += 1; }
                else if !pass(&lists[2]) { counts[3] += 1; found15 += 1; }
                else if !pass(&lists[3]) { counts[2] += 1; }
                else {
                    let (mn, md, k, d) = exact_ml(&v, &cand);
                    // compare with 1/(n+1) and 11/(10n)
                    if mn * (n + 1) < md { below += 1; println!("BELOW-LRC?? {:?} ML={}/{}", v, mn, md); }
                    if mn * (n + 1) == md { counts[0] += 1; } else { assert!(mn * 10 * n <= 11 * md); counts[1] += 1; }
                    found.push((mn, md, v, k, d));
                }
            }
        }
        // Gosper
        let c = s & s.wrapping_neg(); let r = s.wrapping_add(c);
        if r == 0 || r >= limit && nn < 64 && r > limit { break 'outer; }
        s = (((r ^ s) >> 2) / c) | r;
    }
    let _ = prim; let _ = found15;
    println!("SPEC n={} N={} subsets={} | primitive sets with ML: =1/(n+1): {} | (1/(n+1),1.1/n]: {} | (1.1/n,1.25/n]: {} | (1.25/n,1.5/n]: {} | (1.5/n,2/n]: {} | below 1/(n+1): {}", n, nn, total, counts[0], counts[1], counts[2], counts[3], counts[4], below);
    found.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)).then(a.2.cmp(&b.2)));
    // distinct ML values among the near-tight sets
    let mut vals: Vec<(u64, u64, u64)> = Vec::new();
    for f in found.iter() { if let Some(l) = vals.last_mut() { if l.0 == f.0 && l.1 == f.1 { l.2 += 1; continue; } } vals.push((f.0, f.1, 1)); }
    let lt = found.iter().filter(|f| f.0 * n < f.1).count();
    println!("  primitive sets with ML < 1/n: {} (cross-check against the hitting-set program)", lt);
    println!("  ML values <= 1.1/n (value x count): {}", vals.iter().map(|(a, b, c)| format!("{}/{}x{}", a, b, c)).collect::<Vec<_>>().join(" "));
    for f in found.iter().take(plimit) { println!("  SET n={} ML={}/{} (n*ML={:.4}) at t={}/{} V={:?}", n, f.0, f.1, (n * f.0) as f64 / f.1 as f64, f.3, f.4, f.2); }
}
