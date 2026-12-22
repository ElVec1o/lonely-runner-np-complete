/-
# Per-state families: the two offset lemmas

* `offsetP` : for a prime `p ≥ 17`, `1 ≤ b < p` and `M ≥ 64` there is an offset `1 ≤ j < p` with
  `dist1 (b j x / p) ≥ 1/M` for every `x ≡ 1` or `2 (mod p)` (the offset of the unary exclusions:
  `b j ≡ ⌊p/3⌋ (mod p)`).
* `offset1` (Lemma "offsets with one multiplier per family" of the paper) : let `q` be a product of
  distinct primes above `4 C` (`C ≥ 4`), `h ≥ 40 C M` coprime to `q`, `M ≥ 64`, `r` a unit modulo `q`,
  `D` a finite set of integers with at most `8` elements containing `r`, and `1 ≤ z₀ ≤ 4 C`.  Then
  some `1 ≤ j ≤ q` satisfies `dist1 (z₀ j u / (h q)) ≥ 1/M` for every `u ≡ 1 (mod h)` with
  `u r ≡ x (mod q)`, `x ≡ d (mod q)` for some `d ∈ D`, `x ≢ r (mod q)`.
  The proof counts the bad `j` for each of the at most seven residues `m` of `(u-1)/h` modulo `q`
  with `LonelyNPGap2.count_units` and takes a union bound (the proportion of bad `j` is at most `1/8`
  for each residue).
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.LonelyNPGap2

open Finset LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPGap LonelyNPGap2

namespace LonelyNPNS2c

/-! ### The unary offset -/

lemma far_from_int (p w m : ℤ) (hp : 17 ≤ p) (hw1 : 3 * w ≤ p) (hw2 : p ≤ 3 * w + 2) (hm : 4 * m ≤ p)
    (hm0 : 0 ≤ m) (k : ℤ) : m ≤ |w - k * p| ∧ m ≤ |2 * w - k * p| := by
  constructor
  · rw [le_abs]
    rcases le_or_gt k 0 with hk | hk
    · left; nlinarith
    · right; nlinarith
  · rw [le_abs]
    rcases le_or_gt k 0 with hk | hk
    · left; nlinarith
    · rcases eq_or_lt_of_le (show 1 ≤ k from hk) with h1 | h1
      · right; subst h1; nlinarith
      · right; nlinarith

theorem offsetP (p b M : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p) (hb : 1 ≤ b) (hbp : b < p)
    (hM : 64 ≤ M) :
    ∃ j : ℕ, 1 ≤ j ∧ j < p ∧ ∀ x : ℤ, (x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) →
      1 / (M : ℝ) ≤ dist1 ((((b * j : ℕ) : ℤ) * x : ℤ) / (p : ℝ)) := by
  have hp0 : 0 < p := hp.pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  set w : ℕ := p / 3 with hw
  have hw1 : 3 * w ≤ p := by omega
  have hw2 : p ≤ 3 * w + 2 := by omega
  have hw5 : 5 ≤ w := by omega
  have hbc : IsCoprime (b : ℤ) (p : ℤ) := by
    have : Nat.Coprime p b := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact Nat.isCoprime_iff_coprime.2 this.symm
  obtain ⟨u, v, huv⟩ := hbc
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp0
  set j : ℕ := ((u * w) % (p : ℤ)).toNat with hj
  have hj0 : 0 ≤ (u * w) % (p : ℤ) := Int.emod_nonneg _ hpz.ne'
  have hjc : (j : ℤ) = (u * w) % (p : ℤ) := Int.toNat_of_nonneg hj0
  have hbj : ((b * j : ℕ) : ℤ) ≡ (w : ℤ) [ZMOD p] := by
    push_cast
    rw [hjc]
    have h1 : (b : ℤ) * ((u * w) % (p : ℤ)) ≡ b * (u * w) [ZMOD p] :=
      (Int.mod_modEq _ _).mul_left _
    have h2 : (b : ℤ) * (u * w) ≡ w [ZMOD p] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨w * v, by linear_combination (-(w : ℤ)) * huv⟩
    exact h1.trans h2
  have hj1 : 1 ≤ j := by
    by_contra hz
    have hj0' : j = 0 := by omega
    rw [hj0'] at hbj
    simp at hbj
    have := (Int.modEq_iff_dvd.1 hbj.symm)
    simp at this
    have h3 : p ∣ w := by exact_mod_cast this
    have := Nat.le_of_dvd (by omega) h3
    omega
  have hjp : j < p := by
    have : (j : ℤ) < p := by rw [hjc]; exact Int.emod_lt_of_pos _ hpz
    exact_mod_cast this
  refine ⟨j, hj1, hjp, ?_⟩
  set m : ℕ := p / 4 with hmdef
  have hm4 : 4 * m ≤ p := by omega
  have hmM : (p : ℝ) ≤ M * m * 1 := by
    have h1 : p ≤ 64 * m := by omega
    have h2 : (64 : ℝ) * m ≤ M * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)
    have h3 : (p : ℝ) ≤ 64 * m := by exact_mod_cast h1
    linarith
  have hfin : ∀ n : ℤ, (∀ k : ℤ, (m : ℤ) ≤ |n - k * p|) → 1 / (M : ℝ) ≤ dist1 ((n : ℝ) / (p : ℝ)) := by
    intro n hn
    have := dist1_ge_of_int n p hp0 m hn
    refine le_trans ?_ this
    rw [div_le_div_iff₀ hMr hpr]
    linarith
  have hfar := fun k : ℤ => far_from_int p w m (by exact_mod_cast hp17) (by exact_mod_cast hw1)
    (by exact_mod_cast hw2) (by exact_mod_cast hm4) (by positivity) k
  rintro x (hx | hx)
  · have hc := dist1_cong (((b * j : ℕ) : ℤ) * x) (w : ℤ) p hp0
      (by simpa using hbj.mul hx)
    rw [hc]
    exact hfin _ (fun k => (hfar k).1)
  · have hc := dist1_cong (((b * j : ℕ) : ℤ) * x) (2 * (w : ℤ)) p hp0
      (by simpa [mul_comm] using hbj.mul hx)
    rw [hc]
    exact hfin _ (fun k => (hfar k).2)

/-! ### Counting the bad multipliers -/

lemma bad_count (q z0 ρ M : ℕ) (hM : 64 ≤ M) (hq17 : 17 ≤ q) (hz : Nat.Coprime z0 q) (hρ0 : 0 < ρ)
    (hρq : ρ < q) (hdiv17 : ∀ g, g ∣ q → g < q → 17 * g ≤ q) :
    (((range q).filter (fun j : ℕ => dist1 (((j * (z0 * ρ) : ℕ) : ℝ) / ((q : ℕ) : ℝ)) <
      2 / (M : ℝ))).card : ℝ) ≤ q / 8 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set g : ℕ := Nat.gcd ρ q with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hρ0
  have hgq : g ∣ q := Nat.gcd_dvd_right _ _
  have hgρ : g ∣ ρ := Nat.gcd_dvd_left _ _
  have hglt : g < q := lt_of_le_of_lt (Nat.le_of_dvd hρ0 hgρ) hρq
  have h17 := hdiv17 g hgq hglt
  have hQpos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgq) hgpos
  have hcop1 : Nat.Coprime z0 (q / g) := Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgq) hz
  have hcop2 : Nat.Coprime (ρ / g) (q / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hcop : Nat.Coprime (z0 * (ρ / g)) (q / g) := Nat.Coprime.mul_left hcop1 hcop2
  have hθ : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
  have key := count_units g (q / g) (z0 * (ρ / g)) hgpos hQpos hcop (2 / (M : ℝ)) hθ
  have e1 : g * (q / g) = q := Nat.mul_div_cancel' hgq
  have e2 : g * (z0 * (ρ / g)) = z0 * ρ := by
    rw [mul_left_comm, Nat.mul_div_cancel' hgρ]
  rw [e1, e2] at key
  refine key.trans ?_
  have hgr : (g : ℝ) * ((q / g : ℕ) : ℝ) = q := by exact_mod_cast e1
  have h17r : (17 : ℝ) * g ≤ q := by exact_mod_cast h17
  have hqr : (17 : ℝ) ≤ q := by exact_mod_cast hq17
  have hMr64 : (64 : ℝ) ≤ M := by exact_mod_cast hM
  have e3 : (g : ℝ) * (2 * (2 / (M : ℝ)) * ((q / g : ℕ) : ℝ) + 1) = 4 * q / M + g := by
    have : (g : ℝ) * (2 * (2 / (M : ℝ)) * ((q / g : ℕ) : ℝ) + 1) =
        4 * ((g : ℝ) * ((q / g : ℕ) : ℝ)) / M + g := by ring
    rw [this, hgr]
  rw [e3]
  have h4 : 4 * (q : ℝ) / M ≤ q / 16 := by
    rw [div_le_div_iff₀ hMr (by norm_num)]
    nlinarith
  nlinarith


/-! ### The offset lemma for the clause families -/

theorem offset1 (C M h : ℕ) (hC : 4 ≤ C) (hM : 64 ≤ M) (hhb : 40 * C * M ≤ h)
    (Pq : Finset ℕ) (hPp : ∀ p ∈ Pq, p.Prime) (hPZ : ∀ p ∈ Pq, 4 * C < p)
    (q : ℕ) (hq : q = ∏ p ∈ Pq, p) (hq2 : 2 ≤ q) (hcop : Nat.Coprime h q)
    (r : ℤ) (hr : IsCoprime r (q : ℤ)) (D : Finset ℤ) (hD8 : D.card ≤ 8) (hrD : r ∈ D)
    (z0 : ℕ) (hz1 : 1 ≤ z0) (hz2 : z0 ≤ 4 * C) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧ ∀ x : ℤ, (∃ d ∈ D, x ≡ d [ZMOD q]) → ¬ x ≡ r [ZMOD q] →
      ∀ u : ℤ, u ≡ 1 [ZMOD h] → u * r ≡ x [ZMOD q] →
        1 / (M : ℝ) ≤ dist1 ((((z0 : ℕ) : ℤ) * ((j : ℕ) : ℤ) * u : ℤ) / ((h * q : ℕ) : ℝ)) := by
  classical
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hprime : ∀ p, p.Prime → p ∣ q → 17 ≤ p := by
    intro p hp hpq
    rw [hq] at hpq
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpq
    have : p = a := (Nat.prime_dvd_prime_iff_eq hp (hPp a ha)).1 hpa
    subst this
    have := hPZ p ha
    omega
  have hq0 : 0 < q := by omega
  have hdiv17 : ∀ g, g ∣ q → g < q → 17 * g ≤ q := by
    intro g hg hgl
    obtain ⟨k, hk⟩ := hg
    have hgpos : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hk1 : k ≠ 1 := by rintro rfl; omega
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
    have hpq : p ∣ q := by rw [hk]; exact Dvd.dvd.mul_left hpk g
    have h17 := hprime p hp hpq
    have : p ≤ k := Nat.le_of_dvd hkpos hpk
    nlinarith
  have hq17 : 17 ≤ q := by
    have := hdiv17 1 (one_dvd _) (by omega)
    omega
  have hz0cop : Nat.Coprime z0 q := by
    rw [hq]
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((Nat.Prime.coprime_iff_not_dvd (hPp p hp)).2 (fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      have := hPZ p hp
      omega)).symm
  -- the residues of (u-1)/h modulo q that can occur
  set P' : ℕ → Prop := fun ρ => ∃ d ∈ D, ¬ d ≡ r [ZMOD q] ∧
    ((1 + (h : ℤ) * ρ) * r) ≡ d [ZMOD q] with hP'
  set T : Finset ℕ := (range q).filter (fun ρ => 0 < ρ ∧ P' ρ) with hT
  have hTcard : T.card ≤ 7 := by
    let F : ℕ → ℤ := fun ρ => if hx : P' ρ then Classical.choose hx else 0
    have hFspec : ∀ ρ, P' ρ → F ρ ∈ D ∧ ¬ F ρ ≡ r [ZMOD q] ∧
        ((1 + (h : ℤ) * ρ) * r) ≡ F ρ [ZMOD q] := by
      intro ρ hρ
      simp only [F, dif_pos hρ]
      exact Classical.choose_spec hρ
    have hmaps : ∀ ρ ∈ T, F ρ ∈ D.erase r := by
      intro ρ hρ
      have hρ' := (Finset.mem_filter.1 hρ).2.2
      obtain ⟨h1, h2, -⟩ := hFspec ρ hρ'
      exact Finset.mem_erase.2 ⟨fun he => h2 (by rw [he]), h1⟩
    have hinj : Set.InjOn F T := by
      intro ρ hρ ρ' hρ' hF
      have hρ1 := Finset.mem_filter.1 hρ
      have hρ2 := Finset.mem_filter.1 hρ'
      obtain ⟨-, -, h3⟩ := hFspec ρ hρ1.2.2
      obtain ⟨-, -, h4⟩ := hFspec ρ' hρ2.2.2
      rw [hF] at h3
      have h5 : ((1 + (h : ℤ) * ρ) * r) ≡ ((1 + (h : ℤ) * ρ') * r) [ZMOD q] := h3.trans h4.symm
      have h6 : (q : ℤ) ∣ ((h : ℤ) * r) * ((ρ : ℤ) - ρ') := by
        have := Int.modEq_iff_dvd.1 h5
        have e : ((1 + (h : ℤ) * ρ') * r) - ((1 + (h : ℤ) * ρ) * r) =
            -(((h : ℤ) * r) * ((ρ : ℤ) - ρ')) := by ring
        rw [e] at this
        exact (dvd_neg).1 this
      have hcq : IsCoprime (q : ℤ) ((h : ℤ) * r) :=
        IsCoprime.mul_right (Nat.isCoprime_iff_coprime.2 hcop.symm) hr.symm
      have h7 := hcq.dvd_of_dvd_mul_left h6
      have h8 : ((ρ : ℤ) - ρ') = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h7
        rw [abs_lt]
        have := Finset.mem_range.1 hρ1.1
        have := Finset.mem_range.1 hρ2.1
        constructor <;> omega
      omega
    calc T.card ≤ (D.erase r).card := Finset.card_le_card_of_injOn F hmaps hinj
      _ = D.card - 1 := Finset.card_erase_of_mem hrD
      _ ≤ 7 := by omega
  -- the bad multipliers
  let BadR : ℕ → Finset ℕ := fun ρ => (range q).filter
    (fun j : ℕ => dist1 (((j * (z0 * ρ) : ℕ) : ℝ) / ((q : ℕ) : ℝ)) < 2 / (M : ℝ))
  set Bad : Finset ℕ := insert 0 (T.biUnion BadR) with hBad
  have hqr : (17 : ℝ) ≤ q := by exact_mod_cast hq17
  have hBadcard : (Bad.card : ℝ) < q := by
    have h1 : Bad.card ≤ 1 + ∑ ρ ∈ T, (BadR ρ).card := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_biUnion_le (s := T) (t := BadR)
      omega
    have h2 : (∑ ρ ∈ T, ((BadR ρ).card : ℝ)) ≤ T.card * ((q : ℝ) / 8) := by
      calc (∑ ρ ∈ T, ((BadR ρ).card : ℝ)) ≤ ∑ ρ ∈ T, ((q : ℝ) / 8) := by
            apply Finset.sum_le_sum
            intro ρ hρ
            have hρ1 := Finset.mem_filter.1 hρ
            exact bad_count q z0 ρ M hM hq17 hz0cop hρ1.2.1 (Finset.mem_range.1 hρ1.1) hdiv17
        _ = T.card * ((q : ℝ) / 8) := by simp
    have h3 : (Bad.card : ℝ) ≤ 1 + ∑ ρ ∈ T, ((BadR ρ).card : ℝ) := by
      exact_mod_cast h1
    have h4 : (T.card : ℝ) ≤ 7 := by exact_mod_cast hTcard
    nlinarith
  obtain ⟨j, hjmem, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Bad) (t := range q) (by rw [Finset.card_range]; exact_mod_cast hBadcard)
  have hj0 : j ≠ 0 := fun h0 => hjnot (by rw [h0]; exact Finset.mem_insert_self _ _)
  have hjq : j < q := Finset.mem_range.1 hjmem
  have hjgood : ∀ ρ ∈ T, 2 / (M : ℝ) ≤ dist1 (((j * (z0 * ρ) : ℕ) : ℝ) / ((q : ℕ) : ℝ)) := by
    intro ρ hρ
    by_contra hlt
    push Not at hlt
    exact hjnot (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨ρ, hρ, Finset.mem_filter.2 ⟨hjmem, hlt⟩⟩))
  refine ⟨j, by omega, hjq.le, ?_⟩
  rintro x ⟨d, hd, hxd⟩ hxr u hu1 hu2
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hu1.symm
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq0
  have hρ0 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg _ hqz.ne'
  set ρ : ℕ := (m % (q : ℤ)).toNat with hρdef
  have hρc : (ρ : ℤ) = m % (q : ℤ) := Int.toNat_of_nonneg hρ0
  have hρlt : ρ < q := by
    have : (ρ : ℤ) < q := by rw [hρc]; exact Int.emod_lt_of_pos _ hqz
    exact_mod_cast this
  set n : ℤ := m / (q : ℤ) with hn
  have hmn : m = ρ + q * n := by
    have := Int.emod_add_mul_ediv m (q : ℤ)
    rw [← hρc] at this
    linarith
  have hρm : (ρ : ℤ) ≡ m [ZMOD q] := by rw [hρc]; exact Int.mod_modEq m q
  have hρpos : 0 < ρ := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hqm : (q : ℤ) ∣ m := by
      have : m % (q : ℤ) = 0 := by rw [← hρc, h0]; simp
      exact Int.dvd_of_emod_eq_zero this
    have hu3 : u ≡ 1 [ZMOD q] := by
      rw [Int.modEq_iff_dvd]
      have : (1 : ℤ) - u = -((h : ℤ) * m) := by linarith
      rw [this]
      exact (dvd_neg).2 (Dvd.dvd.mul_left hqm _)
    apply hxr
    have := (hu3.mul_right r)
    simp only [one_mul] at this
    exact hu2.symm.trans this
  have hρT : ρ ∈ T := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hρlt, hρpos, d, hd, ?_, ?_⟩
    · exact fun hdr => hxr (hxd.trans hdr)
    · have h1 : (1 + (h : ℤ) * ρ) ≡ u [ZMOD q] := by
        have h2 : (1 + (h : ℤ) * ρ) ≡ 1 + (h : ℤ) * m [ZMOD q] := (hρm.mul_left _).add_left 1
        have e : u = 1 + (h : ℤ) * m := by linarith
        rw [e]; exact h2
      exact ((h1.mul_right r).trans hu2).trans hxd
  have hgood := hjgood ρ hρT
  have hhr : (0 : ℝ) < h := by
    have : 0 < h := by have := hhb; have := hC; have := hM; nlinarith
    exact_mod_cast this
  have hqr0 : (0 : ℝ) < q := by exact_mod_cast hq0
  have hDr : (0 : ℝ) < ((h * q : ℕ) : ℝ) := by push_cast; positivity
  have hu' : (u : ℝ) = 1 + h * (ρ + q * n) := by
    have : u = 1 + (h : ℤ) * ((ρ : ℤ) + q * n) := by rw [← hmn]; linarith
    exact_mod_cast this
  have eq1 : ((((z0 : ℕ) : ℤ) * ((j : ℕ) : ℤ) * u : ℤ) : ℝ) / ((h * q : ℕ) : ℝ) =
      ((j * (z0 * ρ) : ℕ) : ℝ) / ((q : ℕ) : ℝ) + (z0 * j : ℝ) / ((h * q : ℕ) : ℝ) +
        ((z0 * j * n : ℤ) : ℝ) := by
    push_cast
    rw [hu']
    field_simp
    ring
  rw [eq1, dist1_add_int]
  have hB0 : (0 : ℝ) ≤ (z0 * j : ℝ) / ((h * q : ℕ) : ℝ) := by positivity
  have h3 := dist1_le_add (((j * (z0 * ρ) : ℕ) : ℝ) / ((q : ℕ) : ℝ)) ((z0 * j : ℝ) / ((h * q : ℕ) : ℝ))
  rw [abs_of_nonneg hB0] at h3
  have hz0j : (z0 : ℝ) * j ≤ 4 * C * q := by
    have h1 : z0 * j ≤ (4 * C) * q := Nat.mul_le_mul hz2 hjq.le
    exact_mod_cast h1
  have hhr' : (40 : ℝ) * C * M ≤ h := by exact_mod_cast hhb
  have hB : (z0 * j : ℝ) / ((h * q : ℕ) : ℝ) ≤ 1 / (10 * (M : ℝ)) := by
    rw [div_le_div_iff₀ hDr (by positivity)]
    have h40 : (40 : ℝ) * C * M * q ≤ h * q := mul_le_mul_of_nonneg_right hhr' hqr0.le
    have h41 : (z0 : ℝ) * j * (10 * M) ≤ 4 * C * q * (10 * M) :=
      mul_le_mul_of_nonneg_right hz0j (by positivity)
    push_cast
    nlinarith
  have e10 : 1 / (10 * (M : ℝ)) = 1 / (M : ℝ) / 10 := by field_simp
  have e2 : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
  have hpos : 0 < 1 / (M : ℝ) := by positivity
  linarith

end LonelyNPNS2c

#print axioms LonelyNPNS2c.offsetP
#print axioms LonelyNPNS2c.bad_count
#print axioms LonelyNPNS2c.offset1
