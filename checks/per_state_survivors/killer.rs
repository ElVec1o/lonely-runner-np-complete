// for states (b,a) that survive their own family b but have b !| z0 ("unnatural"),
// list which families b' kill them, at level 1/(K*C*M) (K given), exact integers.
fn inv(a: i64, m: i64) -> i64 { let (mut r0, mut r1, mut s0, mut s1) = (m, a.rem_euclid(m), 0i64, 1i64);
  while r1 != 0 { let q = r0 / r1; let t = r0 - q*r1; r0 = r1; r1 = t; let t = s0 - q*s1; s0 = s1; s1 = t; }
  assert!(r0 == 1); s0.rem_euclid(m) }
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn main() {
  let args: Vec<i64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
  let (c, m, h, kk) = (args[0], args[1], args[2], args[3]);
  let bmax = 2*c - 1; let lo = (h + m - 1)/m;
  let fam = |bp: i64| -> Vec<i64> { let bi = inv(bp, h); (lo..=(h-1)/2).map(|cp| bp*((bi*cp)%h)).collect() };
  let fams: Vec<Vec<i64>> = (1..=bmax).map(|bp| fam(bp)).collect();
  let kills = |us: &Vec<i64>, a: i64, d: i64| -> bool { us.iter().any(|&u| { let r = ((u % d)*a) % d; kk*c*m*r.min(d-r) < d }) };
  let mut hist = std::collections::BTreeMap::new(); let mut unn = 0; let mut nat_surv = 0; let mut unn_surv = 0;
  for b in 1..=bmax { let d = b*h; let bi = inv(b, h);
    for a in 0..d { if gcd(a,b) != 1 || a % h == 0 { continue; }
      if kills(&fams[(b-1) as usize], a, d) { continue; }
      let sb = (bi*(a%h))%h; let zi = inv(sb,h); let z0 = zi.min(h-zi);
      let ks: Vec<i64> = (1..=bmax).filter(|&bp| kills(&fams[(bp-1) as usize], a, d)).collect();
      if z0 % b == 0 { if ks.is_empty() { nat_surv += 1; } continue; }
      unn += 1; if ks.is_empty() { unn_surv += 1; println!("UNNATURAL SURVIVOR b={} a={} z0={}", b, a, z0); }
      let first = ks[0]; *hist.entry((b, z0, first)).or_insert(0) += 1;
    } }
  for ((b,z0,f),n) in &hist { println!("b={} z0={} first_killer_family={} count={}", b, z0, f, n); }
  println!("C={} M={} h={} level=1/({}CM): own-family survivors with b!|z0: {}, of which survive all: {}; natural survivors: {}", c,m,h,kk,unn,unn_surv,nat_surv);
}
