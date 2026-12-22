// nsk.rs -- seat the earlier run. Exact integer test of Hypothesis NS for several reference sets.
// usage: nsk C M h K Z mode [maxprint]
//   mode: full   : u = k h + c', 0 <= k <= 2C-2, c' in [ceil(h/M), floor(h/2)]   (the new reference, Thm NS-full)
//         old    : u = b' (b'^-1 c' mod h), 1 <= b' <= 2C-1, same c'               (the earlier run's V_ref)
//         k0     : k = 0 only (control, = old family b'=1)
//         kshort : 0 <= k <= 2C-3 (control: one residue class of k missing for b = 2C-1)
//         cuttop : full, but c' <= floor(h/4) (control)
// For every 1 <= b <= 2C-1 and every a in [0, bh) with gcd(a,b)=1: the state SURVIVES iff
//   dist(u a/(bh)) >= 1/(K C M) for all u, i.e. d*K*C*M >= b*h with d = min(r, bh - r), r = u a mod bh.
// Conclusion tested (NS): h does not divide a and some z1 >= 1 with b z1 <= Z has z1 a = +-1 (mod h).
// In mode full it also checks, for EVERY state, the identity of Step 1:
//   survive  <=>  for all x in [ceil(h/M), floor(h/2)] : dh*K*C*M >= b*h,  dh = min(xa mod h, h - xa mod h),
// and evaluates the integer hypothesis of Lemma refstep at level b/(KCM) with Z_b = floor(Z/b):
//   H(b):  K C M (h + M (Z_b+1)) < b h M (Z_b+1)
// No floats anywhere. Overflow checks on (compile with -C overflow-checks=on).
use std::env;

fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }
fn inv_mod(a: u64, m: u64) -> u64 {
    let (mut t, mut nt, mut r, mut nr) = (0i128, 1i128, m as i128, (a % m) as i128);
    while nr != 0 { let q = r / nr; let tmp = t - q * nt; t = nt; nt = tmp; let tmp = r - q * nr; r = nr; nr = tmp; }
    assert!(r == 1, "not invertible");
    (((t % m as i128) + m as i128) % m as i128) as u64
}
fn is_prime(n: u64) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }

fn main() {
    let a: Vec<String> = env::args().collect();
    let c: u64 = a[1].parse().unwrap();
    let m: u64 = a[2].parse().unwrap();
    let h: u64 = if let Some(t) = a[3].strip_prefix("x") { let mut v: u64 = t.parse::<u64>().unwrap() * c * m; while !is_prime(v) { v += 1; } v } else { a[3].parse().unwrap() };
    let kk: u64 = a[4].parse().unwrap();
    let z: u64 = a[5].parse().unwrap();
    let mode = a[6].as_str();
    let maxprint: usize = if a.len() > 7 { a[7].parse().unwrap() } else { 10 };
    assert!(is_prime(h) && h > 2 * c && m >= 2);
    let lo = (h + m - 1) / m; // ceil(h/M)
    let hi = if mode == "cuttop" { h / 4 } else { h / 2 };
    let bmax = 2 * c - 1;
    let kcm = kk * c * m;
    // reference coefficients, as a flat list (duplicates harmless)
    let mut us: Vec<u64> = Vec::new();
    match mode {
        "full" | "cuttop" => { for cp in lo..=hi { for k in 0..=(2 * c - 2) { us.push(k * h + cp); } } }
        "kshort" => { for cp in lo..=hi { for k in 0..=(2 * c - 3) { us.push(k * h + cp); } } }
        "k0" => { for cp in lo..=hi { us.push(cp); } }
        "old" => {
            for cp in lo..=hi { for bp in 1..=bmax { let cc = (inv_mod(bp, h) * cp) % h; assert!(cc > 0); us.push(bp * cc); } }
        }
        _ => panic!("mode"),
    }
    // table: for s in 1..h-1, z1min(s) = min(s^-1, h - s^-1) mod h
    let mut zmin = vec![0u64; h as usize];
    for s in 1..h { let i = inv_mod(s, h); zmin[s as usize] = i.min(h - i); }
    // refstep hypothesis H(b)
    let mut hyp_all = true;
    for b in 1..=bmax {
        let zb = z / b;
        let lhs = (kcm as u128) * ((h + m * (zb + 1)) as u128);
        let rhs = (b as u128) * (h as u128) * (m as u128) * ((zb + 1) as u128);
        if !(lhs < rhs) { hyp_all = false; }
    }
    println!("nsk C={} M={} h={} K={} Z={} mode={} |U|={} c'in[{},{}] refstep-hypothesis(all b)={}", c, m, h, kk, z, mode, us.len(), lo, hi, hyp_all);
    let (mut states, mut surv, mut nat, mut counter, mut step1_bad) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut maxbz = 0u64; let mut crit_bad = 0u64;
    let mut printed = 0usize;
    for b in 1..=bmax {
        let bh = b * h;
        let (mut sb, mut nb) = (0u64, 0u64);
        for av in 0..bh {
            if gcd(av, b) != 1 { continue; }
            states += 1;
            let mut alive = true;
            for &u in &us {
                let r = ((u % bh) * av) % bh;
                let d = r.min(bh - r);
                if d * kcm < bh { alive = false; break; }
            }
            if mode == "full" {
                let s = av % h;
                let mut alive2 = true;
                for x in lo..=hi { let r = (x * s) % h; let d = r.min(h - r); if d * kcm < bh { alive2 = false; break; } }
                if alive2 != alive { step1_bad += 1; if printed < maxprint { println!("STEP1 MISMATCH b={} a={}", b, av); printed += 1; } }
                // Prop (exact survivor set): survive iff h !| a and every y >= 1 with y*K*C*M < b*h has |lar(y z)| < ceil(h/M), z = z1min(a mod h)
                let pred = if s == 0 { false } else { let zz = zmin[s as usize]; let mut ok = true; let mut y = 1u64;
                    while y * kcm < bh { let r = (y * zz) % h; let l = r.min(h - r); if l >= lo { ok = false; break; } y += 1; } ok };
                if pred != alive { crit_bad += 1; if printed < maxprint { println!("CRITERION MISMATCH b={} a={}", b, av); printed += 1; } }
            }
            if !alive { continue; }
            surv += 1; sb += 1;
            let s = av % h;
            let natural = s != 0 && b * zmin[s as usize] <= z;
            if natural { nat += 1; nb += 1; maxbz = maxbz.max(b * zmin[s as usize]); }
            else {
                counter += 1;
                if printed < maxprint {
                    let zz = if s == 0 { 0 } else { zmin[s as usize] };
                    println!("COUNTEREXAMPLE b={} a={} (a mod h={}, z1min={}, b*z1min={})", b, av, s, zz, b * zz);
                    printed += 1;
                }
            }
        }
        println!("  b={:3} survivors={} natural={}", b, sb, nb);
    }
    println!("RESULT states={} survivors={} natural={} counterexamples={} max_bz1(natural)={} step1_mismatches={} criterion_mismatches={} => {}",
        states, surv, nat, counter, maxbz, step1_bad, crit_bad, if counter == 0 { "NS HOLDS" } else { "NS FAILS" });
}
