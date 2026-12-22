// exact bignum decider: all n-subsets V of [1,N] with ML(V) < 1/n, by hitting-set search (exact integers, u128 masks, N <= 127).
// ML(V) < 1/n  iff  for every time t = k/d (d <= 2N, which contains every pair-sum denominator) some v in V has ||t v|| < 1/n,
// i.e. V meets every mask_t = { v <= N : ||k v / d|| < 1/n }.  Branch on the unhit mask with fewest allowed elements;
// after a branch element is explored it is forbidden in the later branches (each set is produced exactly once).
use std::env;
fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }
fn exact_ml(v: &[u64], nn: u64) -> (u64, u64) {
    let (mut bn, mut bd) = (0u64, 1u64);
    for d in 2..=2 * nn { for k in 1..=d / 2 { if gcd(k, d) != 1 { continue; }
        let mut mn = d; for &x in v { let r = (k * x) % d; let y = r.min(d - r); if y < mn { mn = y; } }
        if mn * bd > bn * d { bn = mn; bd = d; }
    } }
    let g = gcd(bn, bd); (bn / g, bd / g)
}
struct S { masks: Vec<u128>, n: usize, out: Vec<u128>, nodes: u64 }
fn dfs(s: &mut S, cur: u128, size: usize, allowed: u128, unhit: &[u32]) {
    s.nodes += 1;
    if unhit.is_empty() { if size == s.n { s.out.push(cur); } else { s.out.push(cur | (1u128 << 127)); } return; }
    if size == s.n { return; }
    let mut best = 0usize; let mut bc = 1000u32;
    for (i, &m) in unhit.iter().enumerate() { let c = (s.masks[m as usize] & allowed).count_ones(); if c < bc { bc = c; best = i; if c == 0 { return; } } }
    let mut cand = s.masks[unhit[best] as usize] & allowed; let mut al = allowed;
    while cand != 0 {
        let b = cand & cand.wrapping_neg(); cand ^= b; al &= !b;
        let nu: Vec<u32> = unhit.iter().cloned().filter(|&m| s.masks[m as usize] & b == 0).collect();
        dfs(s, cur | b, size + 1, al, &nu);
    }
}
fn main() {
    let a: Vec<String> = env::args().collect();
    let n: u64 = a[1].parse().unwrap(); let nn: u64 = a[2].parse().unwrap(); let show: usize = a[3].parse().unwrap();
    assert!(nn <= 126);
    let mut masks: Vec<u128> = Vec::new();
    for d in 2..=2 * nn { for k in 1..=d / 2 { if gcd(k, d) != 1 { continue; }
        let mut mask = 0u128;
        for v in 1..=nn { let r = (k * v) % d; let y = r.min(d - r); if y * n < d { mask |= 1u128 << (v - 1); } }
        masks.push(mask);
    } }
    masks.sort(); masks.dedup();
    let all: Vec<u32> = (0..masks.len() as u32).collect();
    let mut s = S { masks, n: n as usize, out: Vec::new(), nodes: 0 };
    let allowed: u128 = (1u128 << nn) - 1;
    dfs(&mut s, 0, 0, allowed, &all);
    let small = s.out.iter().filter(|x| *x >> 127 == 1).count();
    let mut res: Vec<(u64, u64, Vec<u64>)> = Vec::new();
    for &x in s.out.iter() { if x >> 127 == 1 { continue; }
        let v: Vec<u64> = (0..nn).filter(|i| (x >> i) & 1 == 1).map(|i| i + 1).collect();
        if v.iter().fold(0, |p, &q| gcd(p, q)) != 1 { continue; }
        let (mn, md) = exact_ml(&v, nn);
        assert!(mn * n < md, "search returned a set with ML >= 1/n");
        res.push((mn, md, v));
    }
    res.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)).then(a.2.cmp(&b.2)));
    println!("HIT n={} N={} masks={} nodes={} primitive n-sets with ML<1/n: {} | smaller sets with ML<1/n (would contradict LRC for fewer speeds): {}", n, nn, s.masks.len(), s.nodes, res.len(), small);
    let mut i = 0;
    while i < res.len() {
        let mut j = i; while j < res.len() && res[j].0 == res[i].0 && res[j].1 == res[i].1 { j += 1; }
        let (mn, md) = (res[i].0, res[i].1);
        // Kravitz form s/(s n + 1)?
        let kr = md == mn * n + 1; let kk = md as i64 - (mn * n) as i64;
        let below = mn * (n + 1) < md;
        println!("  VALUE {}/{} count={} form s/(sn+1): {}{} | examples: {}", mn, md, j - i, if kr { format!("yes (s={})", mn) } else { format!("NO (= s/(sn+k) with s={} k={})", mn, kk) }, if below { " BELOW 1/(n+1) ??" } else { "" }, res[i..j].iter().take(show).map(|r| format!("{:?}", r.2)).collect::<Vec<_>>().join(" "));
        i = j;
    }
}
