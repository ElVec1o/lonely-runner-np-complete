// Bookkeeping for the log log theorem. Integer arithmetic (u128, checked) for all sizes; f64 only for printed ratios.
fn primes_upto(n: usize) -> Vec<u128> { let mut s = vec![true; n + 1]; let mut v = vec![]; for i in 2..=n { if s[i] { v.push(i as u128); let mut j = i * i; while j <= n { s[j] = false; j += i; } } } v }
fn main() {
    let pr = primes_upto(60000);
    println!("# part 1: for each prime y: h=y#, M=h-1, omega(h), phi(h)/2, ratio phi(h)/(2h), Mertens e^-gamma/(2 ln y)");
    let mut h: u128 = 1; let mut om = 0u32; let mut ph: u128 = 1;
    for &y in pr.iter().take(40) {
        let h2 = match h.checked_mul(y) { Some(x) => x, None => { println!("(u128 overflow beyond y={})", y); break; } };
        h = h2; om += 1; ph *= y - 1;
        let m = h - 1;
        let lny = (y as f64).ln();
        println!("y={:3} h={} omega={} phi/2/h={:.5} mertens_est={:.5} (1+ phi/2h) ln y ={:.4} ; log y={:.3}", y, h, om, (ph as f64) / 2.0 / (h as f64), 0.5614594835668851 / 2.0 / lny * 2.0 / 2.0 * 1.0, (ph as f64) / 2.0 / (h as f64) * lny, lny);
        let _ = m;
    }
    println!("# part 2: formulas with nu variables, m=ceil(4.3 nu) clauses; B = B0 (nu+m+2)^5; least primorial h>=B; checks of the proof");
    println!("# cols: B0 nu m | y h | p_nu | p_nu^3<=h-2 | E+omega+2 <= M/ln y ? (ratio) | n_ub | (n_ub+1)/M-1 | loglog n | A_eff=(ratio)*loglog n | ln y >= loglog(n)/2 ?");
    for &b0 in &[1u128, 100, 10000] {
        for &nu in &[3usize, 5, 10, 20, 50, 100, 300, 1000, 3000] {
            let m = (43 * nu + 9) / 10; let sz = (nu + m + 2) as u128;
            let b = match sz.checked_pow(5).and_then(|x| x.checked_mul(b0)) { Some(x) => x, None => continue };
            // least primorial >= B
            let mut h: u128 = 1; let mut om = 0usize; let mut ph: u128 = 1; let mut y = 0u128; let mut ok = true;
            for &p in pr.iter() { match h.checked_mul(p) { Some(x) => { h = x; om += 1; ph *= p - 1; y = p; if h >= b { break; } } None => { ok = false; break; } } }
            if !ok || h < b { println!("B0={} nu={} : B={} exceeds u128 primorials", b0, nu, b); continue; }
            let mm = h - 1;
            // first nu primes larger than y
            let ps: Vec<u128> = pr.iter().cloned().filter(|&p| p > y).take(nu).collect();
            if ps.len() < nu { println!("prime table too short"); continue; }
            let pnu = *ps.last().unwrap();
            let e: u128 = nu as u128 + ps.iter().map(|&p| p - 3).sum::<u128>() + m as u128;
            let cond1 = pnu.pow(3) <= h - 2;
            let lny = (y as f64).ln();
            let need = (e + om as u128 + 2) as f64; let cap = (mm as f64) / lny;
            let cond2 = need <= cap;
            let n_ub = (mm - 1) + ph / 2 + om as u128 + e;
            let r = ((n_ub + 1) as f64) / (mm as f64) - 1.0;
            let ll = (n_ub as f64).ln().ln();
            println!("B0={:5} nu={:4} m={:5} | y={:3} h={:e} | p_nu={:6} | {} | {} ({:.2e}) | n_ub={:e} | {:.5} | {:.3} | {:.3} | {}", b0, nu, m, y, h as f64, pnu, cond1, cond2, need / cap, n_ub as f64, r, ll, r * ll, lny >= ll / 2.0);
        }
    }
}
