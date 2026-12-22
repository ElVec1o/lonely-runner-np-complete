// poly.rs -- Brute-force classification of the maps f:{+-1}^k -> {odd w, |w|<=W} that satisfy
// (O) f(-s) = -f(s) and (Q) f(s)+f(s^{ij}) = f(s^i)+f(s^j) for all s and i<j (s^i = s with coordinate i flipped).
// Claim: these are exactly f(s) = sum_j alpha_j s_j with alpha integer, sum alpha odd, sum |alpha_j| <= W.
// Controls: without (O), or without (Q), other maps appear.
fn lin_count(k: usize, w: i32) -> u64 { // number of integer alpha in Z^k with sum odd and l1 norm <= W
    fn rec(k: usize, left: i32, sum: i32) -> u64 { if k == 0 { return (sum.rem_euclid(2) == 1) as u64; }
        let mut c = 0; for a in -left..=left { c += rec(k - 1, left - a.abs(), sum + a); } c }
    rec(k, w, 0)
}
fn is_linear(k: usize, f: &[i32]) -> bool { // f(s) = sum alpha_j s_j with alpha_j = (f(all +) - f(flip j))/2
    let n = 1usize << k; let mut al = vec![0i32; k];
    for j in 0..k { let d = f[0] - f[1 << j]; if d % 2 != 0 { return false; } al[j] = d / 2; }
    for s in 0..n { let mut v = 0; for j in 0..k { v += if s >> j & 1 == 0 { al[j] } else { -al[j] }; } if v != f[s] { return false; } }
    true
}
fn run(k: usize, w: i32, use_o: bool, use_q: bool) -> (u64, u64) {
    let n = 1usize << k; let vals: Vec<i32> = (-w..=w).filter(|x| x.rem_euclid(2) == 1).collect();
    let mask = n - 1; let mut f = vec![0i32; n]; let mut total = 0u64; let mut nonlin = 0u64;
    // free points: with (O) the points s with top bit 0; otherwise all
    let free: Vec<usize> = if use_o { (0..n / 2).collect() } else { (0..n).collect() };
    let m = free.len(); let mut idx = vec![0usize; m];
    loop {
        for (i, &s) in free.iter().enumerate() { f[s] = vals[idx[i]]; if use_o { f[s ^ mask] = -vals[idx[i]]; } }
        let mut ok = true;
        if use_q { 'o: for s in 0..n { for i in 0..k { for j in i + 1..k {
            if f[s] + f[s ^ (1 << i) ^ (1 << j)] != f[s ^ (1 << i)] + f[s ^ (1 << j)] { ok = false; break 'o; } } } } }
        if ok { total += 1; if !is_linear(k, &f) { nonlin += 1; } }
        let mut i = 0; loop { if i == m { return (total, nonlin); } idx[i] += 1; if idx[i] < vals.len() { break; } idx[i] = 0; i += 1; }
    }
}
fn main() {
    println!("k W | maps with (O),(Q) | of these non-linear | predicted count | control no (O): total/nonlinear | control no (Q): total/nonlinear");
    for &(k, w) in &[(2usize, 1i32), (2, 3), (2, 5), (2, 7), (3, 1), (3, 3), (3, 5), (3, 7), (4, 1), (4, 3), (4, 5)] {
        let (t, nl) = run(k, w, true, true); let pred = lin_count(k, w);
        let c1 = if k <= 3 && w <= 5 { run(k, w, false, true) } else { (0, 0) };
        let c2 = run(k, w, true, false);
        println!("{} {} | {} | {} | {} {} | {}/{} | {}/{}", k, w, t, nl, pred, if t == pred && nl == 0 { "OK" } else { "MISMATCH" }, c1.0, c1.1, c2.0, c2.1);
    }
}
