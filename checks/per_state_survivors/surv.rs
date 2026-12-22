// survivors of the per-b reference families at idealised states y = a/b (exact integers).
fn inv(a: i64, m: i64) -> i64 { let (mut r0, mut r1, mut s0, mut s1) = (m, a.rem_euclid(m), 0i64, 1i64);
  while r1 != 0 { let q = r0 / r1; let t = r0 - q*r1; r0 = r1; r1 = t; let t = s0 - q*s1; s0 = s1; s1 = t; }
  assert!(r0 == 1, "not invertible"); s0.rem_euclid(m) }
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn main() {
  let args: Vec<i64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
  let (c, m, h) = (args[0], args[1], args[2]);
  let bmax = 2*c - 1;
  // all reference coefficients u = b' * (b'^{-1} c' mod h)
  let mut us: Vec<i64> = vec![];
  for bp in 1..=bmax { let bi = inv(bp, h); let lo = (h + m - 1)/m; for cp in lo..=(h-1)/2 { us.push(bp * ((bi*cp) % h)); } }
  // checks: yes condition ||u/h|| >= 1/M  <=>  M*min(u mod h, h - u mod h) >= h
  for &u in &us { let r = u % h; assert!(m * r.min(h - r) >= h); }
  let mut tot = 0; let mut nat = 0; let mut unnat = 0; let mut maxz = 0;
  for b in 1..=bmax { let d = b*h; let bi = inv(b, h);
    for a in 0..d { if gcd(a, b) != 1 || a % h == 0 { continue; }
      let mut ok = true;
      for &u in &us { let r = ((u % d) * a) % d; if c*m*r.min(d - r) < d { ok = false; break; } }
      if !ok { continue; }
      tot += 1; let sb = (bi * (a % h)) % h; let zi = inv(sb, h); let z0 = zi.min(h - zi);
      if z0 > maxz { maxz = z0; }
      if z0 % b == 0 { nat += 1; } else { unnat += 1; if unnat <= 10 { println!("UNNATURAL b={} a={} z0={}", b, a, z0); } }
    } }
  println!("C={} M={} h={} survivors={} natural(b|z0)={} unnatural={} max z0={}", c, m, h, tot, nat, unnat, maxz);
}
