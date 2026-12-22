// Lemma Ubound check: for M in 2..=MM, m in (M, MAXM]: U(m,M)=#{units rho mod m: |rho|<m/M}; test U/phi <= (2/M)*B(M), B(M)=max(50, max_{M<m'<=M^2} m'/phi(m'))
// exact integer comparison: U * M * phi_den ... we compare U*M*Bnum... use rational B = bn/bd.
fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mm: u64 = a[1].parse().unwrap(); let maxm_mult: u64 = a[2].parse().unwrap(); // m up to M^mult
    let top: u64 = (mm as u64).pow(maxm_mult as u32);
    let lim = top.max(mm * mm) as usize + 1;
    let mut phi: Vec<u64> = (0..=lim as u64).collect();
    for p in 2..=lim { if phi[p] == p as u64 { let mut k = p; while k <= lim { phi[k] -= phi[k] / p as u64; k += p; } } }
    let mut worst_ratio_num = 0u64; let mut worst_ratio_den = 1u64; let mut viol = 0u64; let mut checked = 0u64;
    let (mut wm, mut wmm) = (0, 0);
    let mut max_ratio_gt_m2 = (0u64, 1u64); // max of M*U/(2 phi) for m > M^2
    for m_ in 2..=mm {
        // B(M) as rational: max over m' in (M, M^2] of m'/phi(m'), compare with 50
        let mut bn = 50u64; let mut bd = 1u64;
        for mp in (m_ + 1)..=(m_ * m_) { let (n, d) = (mp, phi[mp as usize]); if n * bd > bn * d { bn = n; bd = d; } }
        let maxm = (m_.pow(maxm_mult as u32)) as usize;
        for m in (m_ + 1) as usize..=maxm {
            // units rho in [1, N], N = floor((m-1)/M)
            let n = ((m as u64) - 1) / m_;
            let mut cnt = 0u64;
            for b in 1..=n { if gcd(b, m as u64) == 1 { cnt += 1; } }
            let u = 2 * cnt; // U(m,M)
            // ratio r = M*U/(2 phi) should be <= B
            let (rn, rd) = (m_ * u, 2 * phi[m]);
            checked += 1;
            if rn * bd > bn * rd { viol += 1; }
            if rn * worst_ratio_den > worst_ratio_num * rd { worst_ratio_num = rn; worst_ratio_den = rd; wm = m; wmm = m_; }
            if (m as u64) > m_ * m_ && rn * max_ratio_gt_m2.1 > max_ratio_gt_m2.0 * rd { max_ratio_gt_m2 = (rn, rd); }
        }
    }
    println!("checked={} violations_of_Ubound={} worst ratio M*U/(2phi)={}/{} at M={} m={} ; max over m>M^2 = {}/{}", checked, viol, worst_ratio_num, worst_ratio_den, wmm, wm, max_ratio_gt_m2.0, max_ratio_gt_m2.1);
}
