// own code. Exact integer arithmetic (u64/u128/i128), overflow checks on (build with -C overflow-checks=on).
// Modes: ns, sizes, yes
use std::env;

fn gcd(a: u128, b: u128) -> u128 { if b == 0 { a } else { gcd(b, a % b) } }
fn egcd(a: i128, b: i128) -> (i128, i128, i128) {
    if b == 0 { (a, 1, 0) } else { let (g, x, y) = egcd(b, a % b); (g, y, x - (a / b) * y) }
}
fn inv(a: u128, m: u128) -> u128 {
    let (g, x, _) = egcd((a % m) as i128, m as i128);
    assert!(g == 1, "inv: not coprime {} {}", a, m);
    (((x % m as i128) + m as i128) % m as i128) as u128
}
fn mulmod(a: u128, b: u128, m: u128) -> u128 { // a,b < 2^63 assumed for plain mult; use fallback otherwise
    if let Some(p) = a.checked_mul(b) { p % m } else {
        let mut r = 0u128; let mut a = a % m; let mut b = b;
        while b > 0 { if b & 1 == 1 { r = (r + a) % m; } a = (a * 2) % m; b >>= 1; }
        r
    }
}
fn powmod(mut a: u128, mut e: u128, m: u128) -> u128 {
    let mut r = 1u128; a %= m;
    while e > 0 { if e & 1 == 1 { r = mulmod(r, a, m); } a = mulmod(a, a, m); e >>= 1; }
    r
}
fn is_prime(n: u128) -> bool {
    if n < 2 { return false; }
    for p in [2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] { if n % p == 0 { return n == p; } }
    let mut d = n - 1; let mut s = 0; while d % 2 == 0 { d /= 2; s += 1; }
    'w: for a in [2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 { continue; }
        for _ in 0..s - 1 { x = mulmod(x, x, n); if x == n - 1 { continue 'w; } }
        return false;
    }
    true
}
fn next_prime(mut n: u128) -> u128 { while !is_prime(n) { n += 1; } n }
fn crt(res: &[(u128, u128)]) -> (u128, u128) { // (residue, modulus), pairwise coprime
    let mut x = 0u128; let mut m = 1u128;
    for &(r, mi) in res {
        // x + m*t = r mod mi
        let t = ((r % mi + mi - x % mi) % mi) * inv(m % mi, mi) % mi;
        x += m * t; m *= mi;
    }
    (x % m, m)
}
fn labs(n: u128, m: u128) -> u128 { let r = n % m; r.min(m - r) } // least absolute residue magnitude
fn cdiv(a: u128, b: u128) -> u128 { (a + b - 1) / b }

fn mode_ns(args: &[String]) {
    // ns Cmin Cmax M K zmult lam1,lam2,...   (Z = zmult*C)
    let cmin: u128 = args[0].parse().unwrap(); let cmax: u128 = args[1].parse().unwrap();
    let m: u128 = args[2].parse().unwrap(); let kk: u128 = args[3].parse().unwrap();
    let zm: u128 = args[4].parse().unwrap();
    let lams: Vec<u128> = args[5].split(',').map(|x| x.parse().unwrap()).collect();
    for c in cmin..=cmax { for &lam in &lams {
        let h = next_prime(lam * c * m);
        if h % m == 0 { continue; }
        let z = zm * c;
        let clo = cdiv(h, m); let chi = h / 2;
        let (mut states, mut surv, mut nonnat, mut mism, mut maxbz, mut extra) = (0u64, 0u64, 0u64, 0u64, 0u128, 0u64);
        let mut surv_bz_le_2c = 0u64;
        for b in 1..=(2 * c - 1) {
            let bh = b * h;
            for a in 0..bh {
                if gcd(a, b) != 1 { continue; }
                states += 1;
                // direct definition: all u = k h + c', 0<=k<=b-1, ceil(h/M)<=c'<=floor(h/2)
                let mut ok = true;
                'o: for k in 0..b { for cp in clo..=chi {
                    let u = k * h + cp;
                    let d = labs(u * a, bh);
                    if d * kk * c * m < bh { ok = false; break 'o; }
                } }
                // criterion of Prop survexact
                let crit = if a % h == 0 { false } else {
                    let ai = inv(a % h, h); let zz = labs(ai, h); // |least abs residue of a^{-1}|
                    let mut good = true; let mut y = 1u128;
                    while y * kk * c * m < bh { if labs(y * zz, h) >= clo { good = false; break; } y += 1; }
                    good
                };
                if crit != ok { mism += 1; }
                if ok {
                    surv += 1;
                    // natural: exists z1>=1, b z1 <= Z, z1 a == +-1 mod h
                    let mut nat = false; let mut z1 = 1u128; let mut zfound = 0;
                    while b * z1 <= z { let r = (z1 * (a % h)) % h; if r == 1 || r == h - 1 { nat = true; zfound = z1; break; } z1 += 1; }
                    if !nat { nonnat += 1; }
                    // bz with z = |least abs residue of a^-1|
                    if a % h != 0 { let zz = labs(inv(a % h, h), h); let bz = b * zz; if bz > maxbz { maxbz = bz; } if bz <= 2 * c { surv_bz_le_2c += 1; } else { extra += 1; } let _ = zfound; }
                }
            }
        }
        println!("ns C={} M={} K={} Z={}C lam={} h={} states={} surv={} nonnatural={} critMismatch={} maxbz={} surv_bz<=2C={} surv_bz>2C={}",
            c, m, kk, zm, lam, h, states, surv, nonnat, mism, maxbz, surv_bz_le_2c, extra);
    } }
}

fn sizes_one(c: u128, e: u128, nu: u128, m: u128) -> (u128, u128, u128, u128, u128, u128, u128) {
    let mm = 64u128;
    let z = 4 * c; let n = 4 * c * mm;
    let h = next_prime(40 * c * mm);
    let mut ps = vec![]; let mut p = z + 1;
    while (ps.len() as u128) < nu { p = next_prime(p); ps.push(p); p += 1; }
    let sump: u128 = ps.iter().map(|&p| p - 3).sum();
    let x = sump + m;
    let clock = n - n / mm;
    let rf = (2 * c - 1) * (h / 2 - cdiv(h, mm) + 1);
    let v0 = (2 * c - 1) * nu;
    let mut nat = 0u128; for b in 1..=(2 * c - 1) { nat += z / b; }
    let vx = nat * x;
    let _ = e;
    (clock, rf, v0, vx, clock + rf + v0 + vx, h, nat)
}
fn mode_sizes(_args: &[String]) {
    // cases: (C, E, K); nu = ceil(E/5), m = E - nu
    let cases = [(4u128, 4u128, 0u128), (1024, 32, 2), (1u128 << 20, 1024, 2), (134217728, 512, 3), (64, 64, 1), (1u128<<21, 128, 2)];
    for &(c, e, k) in &cases {
        let nu = (e + 4) / 5; let m = e - nu;
        let (cl, rf, v0, vx, tot, h, nat) = sizes_one(c, e, nu, m);
        let ratio = (c as f64).ln() / (tot as f64).ln();
        let lim = if k == 0 { 0.0 } else { k as f64 / (2.0 * k as f64 + 1.0) };
        println!("sizes C={} E={} K={} nu={} m={} h={} clock={} ref={} V0={} Nat={} VX={} |V|={} logC/log|V|={:.4} limit={:.4} ref/C^2={:.2}",
            c, e, k, nu, m, h, cl, rf, v0, nat, vx, tot, ratio, lim, rf as f64 / (c as f64 * c as f64));
    }
}

// ---------- yes-side + exclusion-kill + distinctness at C>=4, M=64 ----------
fn mode_yes(args: &[String]) {
    // yes C M  (nu = 3 variables, 2 clauses)
    let c: u128 = args[0].parse().unwrap(); let m: u128 = args[1].parse().unwrap();
    let z = 4 * c; let n = 4 * c * m;
    let h = next_prime(40 * c * m);
    let mut ps = vec![]; let mut p = z + 1; for _ in 0..3 { p = next_prime(p); ps.push(p); p += 1; }
    let pp: u128 = ps.iter().product();
    let l = h * pp; let lam = m * l;
    // exclusions: unary (r,p) 3<=r<=p-1 ; clauses: patterns over (p0,p1,p2) residues in {1,2}
    let mut xs: Vec<(u128, u128)> = vec![];
    for &p in &ps { for r in 3..p { xs.push((r, p)); } }
    let clauses: Vec<[u128; 3]> = vec![[1, 2, 1], [2, 2, 1]];
    for cl in &clauses { let (r, _) = crt(&[(cl[0], ps[0]), (cl[1], ps[1]), (cl[2], ps[2])]); xs.push((r, pp)); }
    // satisfying x: assignment avoiding falsification of every clause: residue vector != clause vector for all
    let mut xsol = None;
    for mask in 0..8u32 {
        let v = [1 + (mask & 1) as u128, 1 + ((mask >> 1) & 1) as u128, 1 + ((mask >> 2) & 1) as u128];
        if clauses.iter().all(|cl| *cl != v) { xsol = Some(v); break; }
    }
    let v = xsol.unwrap();
    let (xval, _) = crt(&[(v[0], ps[0]), (v[1], ps[1]), (v[2], ps[2])]);
    // natural pairs
    let mut nat: Vec<(u128, u128)> = vec![];
    for b in 1..=(2 * c - 1) { let mut z1 = 1; while b * z1 <= z { nat.push((b, z1)); z1 += 1; } }
    // speeds
    let mut speeds: Vec<u128> = vec![];
    let mut tags: Vec<u8> = vec![]; // 0 clock 1 ref 2 V0 3 VX
    for j in 1..=n { if j % m != 0 { speeds.push(j * l); tags.push(0); } }
    let lh = lam / h;
    let (clo, chi) = (cdiv(h, m), h / 2);
    for k in 0..=(2 * c - 2) { for cp in clo..=chi { speeds.push((k * h + cp) * lh); tags.push(1); } }
    // V0 offsets
    let mut jbp = std::collections::HashMap::new();
    for b in 1..=(2 * c - 1) { for &p in &ps {
        // w nearest to p/3
        let w = (p + 1) / 3; let w = if (3 * w as i128 - p as i128).abs() <= (3 * (w - 1) as i128 - p as i128).abs() { w } else { w - 1 };
        let j = w * inv(b, p) % p;
        assert!(j >= 1 && j < p);
        // verify the property
        let bj = b * j % p; assert!(m * labs(bj, p) >= p && m * labs(2 * bj, p) >= p);
        jbp.insert((b, p), j);
        speeds.push(b * j * (lam / p)); tags.push(2);
    } }
    // V_X offsets per family
    let mut fam_fail = 0u64; let mut maxj_ratio = 0f64;
    let mut vx_info: Vec<(u128, u128, u128, u128, u128, u128)> = vec![]; // (b,z1,r,q,j,e)
    for &(b, z1) in &nat { for &(r, q) in &xs {
        let hq = h * q;
        let shat = crt(&[(1, h), (r % q, q)]).0;
        let sinv = inv(shat, hq);
        // D: x mod q in {1,2}^a ; for unary: {1,2,r}
        let mut dset: Vec<u128> = vec![];
        if q == pp { for mask in 0..8u32 { let vv = [1 + (mask & 1) as u128, 1 + ((mask >> 1) & 1) as u128, 1 + ((mask >> 2) & 1) as u128]; dset.push(crt(&[(vv[0], ps[0]), (vv[1], ps[1]), (vv[2], ps[2])]).0); } }
        else { dset.push(1); dset.push(2); dset.push(r); }
        dset.sort(); dset.dedup();
        let us: Vec<u128> = dset.iter().filter(|&&x| x != r % q).map(|&x| crt(&[(1, h), (x * inv(r % q, q) % q, q)]).0).collect();
        let z0 = b * z1;
        let mut found = 0u128;
        for j in 1..=q { if us.iter().all(|&u| { let d = (z0 * j % hq) * u % hq; m * d.min(hq - d) >= hq }) { found = j; break; } }
        if found == 0 { fam_fail += 1; continue; }
        maxj_ratio = maxj_ratio.max(found as f64 / q as f64);
        let e = z1 * found % hq * sinv % hq; assert!(e > 0);
        vx_info.push((b, z1, r, q, found, e));
        speeds.push(b * e * (lam / (hq))); tags.push(3);
    } }
    println!("yes C={} M={} h={} primes={:?} P={} Lambda={} N={} |nat|={} |X|={} families_without_offset={} max j/q={:.3}", c, m, h, ps, pp, lam, n, nat.len(), xs.len(), fam_fail, maxj_ratio);
    // distinctness
    let total = speeds.len(); let mut s2 = speeds.clone(); s2.sort(); s2.dedup();
    println!("  speeds listed={} distinct={} (collisions={})", total, s2.len(), total - s2.len());
    for tg in 0..4u8 { let mut v: Vec<u128> = speeds.iter().zip(tags.iter()).filter(|(_, &t)| t == tg).map(|(&x, _)| x).collect(); let n0 = v.len(); v.sort(); v.dedup(); println!("   tag {} listed={} distinct={}", tg, n0, v.len()); }
    // yes side at t = a0/Lambda
    let (a0, _) = crt(&[(1, m), (1, h), (xval % pp, pp)]);
    let mut minratio = u128::MAX; let mut bad = 0u64; let mut per_tag_min = [u128::MAX; 4];
    for (i, &sv) in speeds.iter().enumerate() {
        let r = (sv % lam) * (a0 % lam) % lam; let d = r.min(lam - r);
        // d/lam >= 1/m iff m*d >= lam; record m*d*1000/lam
        let sc = m * d * 1000 / lam;
        if m * d < lam { bad += 1; }
        if sc < minratio { minratio = sc; }
        if sc < per_tag_min[tags[i] as usize] { per_tag_min[tags[i] as usize] = sc; }
    }
    println!("  YES-SIDE: violations of dist>=1/M = {} ; min(M*dist) x1000 overall {} (clock {}, ref {}, V0 {}, VX {})", bad, minratio, per_tag_min[0], per_tag_min[1], per_tag_min[2], per_tag_min[3]);
    // exclusion-kill test at theta=0: states t*Lambda = a/b, a == 1/z1 mod h, a==1 mod b, a mod P = s*z1^{-1}
    let mut tested = 0u64; let mut unkilled = 0u64; let mut zero_cls = 0u64; let mut excl_cls = 0u64; let mut maxkill = 0f64;
    for &(b, z1) in &nat {
        let ahz = inv(z1, h);
        let famx: Vec<&(u128, u128, u128, u128, u128, u128)> = vx_info.iter().filter(|t| t.0 == b && t.1 == z1).collect();
        // enumerate s mod P (all classes)
        for s in 0..pp {
            let bad_class = ps.iter().any(|&p| s % p == 0) || xs.iter().any(|&(r, q)| s % q == r % q);
            if !bad_class { continue; }
            tested += 1;
            if ps.iter().any(|&p| s % p == 0) { zero_cls += 1; } else { excl_cls += 1; }
            let ap = s * inv(z1, pp) % pp;
            let (a, _) = crt(&[(1 % b, b), (ahz, h), (ap, pp)]);
            // a coprime to b? a==1 mod b so yes
            let mut killed = false; let mut kd = 1f64;
            // V0 speeds of this b
            for &p in &ps { let u = b * jbp[&(b, p)]; let bd = b * p; let d = labs(u * a, bd); let rel = d as f64 / bd as f64; if rel * ((c * m) as f64) < 1.0 { killed = true; } if rel < kd { kd = rel; } }
            for t in &famx { let (_, _, _, q, _, e) = **t; let bd = b * h * q; let u = b * e; let d = labs(u * a, bd); let rel = d as f64 / bd as f64; if (d * c * m) < bd { killed = true; } if rel < kd { kd = rel; } }
            if !killed { unkilled += 1; }
            let r = kd * (c * m) as f64; if r > maxkill { maxkill = r; }
        }
    }
    println!("  KILL TEST (theta=0): bad-class states tested={} (zero-class {} , exclusion-class {}), not killed at level 1/(CM) = {}, (worst min-dist*CM over killed ones among all = {:.4}, must be <1)", tested, zero_cls, excl_cls, unkilled, maxkill);
}

fn main() {
    let a: Vec<String> = env::args().collect();
    match a[1].as_str() {
        "ns" => mode_ns(&a[2..]),
        "sizes" => mode_sizes(&a[2..]),
        "yes" => mode_yes(&a[2..]),
        _ => panic!("mode"),
    }
}
