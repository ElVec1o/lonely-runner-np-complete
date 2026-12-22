/-
# Coprime lifting with a pinning prime: the lifting and transfer lemmas

Self-contained on top of `LonelyNP` (imports Mathlib and `LonelyNP` only).  This file formalises the
pinning subsection of the note "The computational complexity of deciding loneliness for sets of
integer speeds" (V. Bonfioli, draft, December 2026): the definition of a pinning certificate, the
lifting lemma with offset `ϖ` (called `liftm` in the note) and the transfer lemma.

Conventions as in `LonelyNP`: `dist1 x` is the distance from `x` to the nearest integer and
`Lonely V δ` says that some real time `t` has `δ ≤ dist1 (t * v)` for all `v ∈ V`.  Throughout `ϖ`
(written `vp` in the code) is the pinning prime.

* `PairCop V`: the elements of `V` are pairwise coprime.
* `liftSet Q vp A = {Q a + vp : a ∈ A}`; `QCond vp A P Q` lists the hypotheses on `Q` of the lifting
  lemma: `Q` positive, larger than every element of `P`, not divisible by `vp`, and divisible by
  every prime other than `vp` dividing `∏_{a<a'} (a'-a) * ∏_{p∈P} p`.
* `liftm` (Lemma "Lifting with offset"): under `QCond`, `P ∪ liftSet Q vp A` is pairwise coprime
  (for `P` pairwise coprime and `A`, `P` free of multiples of `vp`).  `liftQ` is an explicit
  computable `Q` (`2^s` times the `vp`-free part of the product) and `liftQ_cond` shows it satisfies
  `QCond` once `2^s` is large.
* `Cert`: a pinning certificate (the conditions (P1), (P2) of the note, in real form).
* `transfer_complete` (Transfer, part (a)) and `transfer_sound` (part (b)): if the base set is
  lonely at `δY + μ` and `Q` is large then the lifted set is lonely at `δY`; if the lifted set is
  lonely at `δN` then the base set is lonely at `δN - vp * η`.
* `cert_of_checks`: a certificate from decidable natural-number checks ((P1) by residues, (P2) by a
  grid of `N` cells, `p2_of_cells`); `cert_3_8`, `cert_1_3`, `cert_3_10`, `cert_1_4`, `cert_1_5`,
  `cert_1_6`, `cert_gap`: the rows of the certificate table except `1/10`, checked by `decide +kernel`.
* `basem_residues`, `basem_not_dvd` (Lemma "bases without multiples of `vp`", arithmetic form) and
  `kappaAdj_spec` (the replacement `κ ↦ vp κ`).
* `coprimeall_reduction` (Theorem "pairwise coprime speeds below 3/8" at the `Lonely` level, base
  reduction not included) and its instances `coprime_3_8`, `coprime_gap`.
-/
import Mathlib
import LRSpectrumFull.LonelyNP

open Finset LonelyNP

namespace LonelyNPCoprime

/-! ### Pairwise coprimality and the lifted set -/

/-- The elements of `V` are pairwise coprime. -/
def PairCop (V : Finset ℕ) : Prop := ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Nat.Coprime x y

/-- The lifted speeds `Q a + vp`, `a ∈ A`. -/
def liftSet (Q vp : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun a => Q * a + vp)

/-- The product of the positive differences of `A`. -/
def diffProd (A : Finset ℕ) : ℕ := ∏ x ∈ (A ×ˢ A).filter (fun x => x.1 < x.2), (x.2 - x.1)

/-- Hypotheses on `Q` in the lifting lemma. -/
def QCond (vp : ℕ) (A P : Finset ℕ) (Q : ℕ) : Prop :=
  0 < Q ∧ (∀ p ∈ P, p < Q) ∧ ¬ vp ∣ Q ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ vp → ℓ ∣ diffProd A * ∏ p ∈ P, p → ℓ ∣ Q

lemma mem_liftSet {Q vp : ℕ} {A : Finset ℕ} {v : ℕ} :
    v ∈ liftSet Q vp A ↔ ∃ a ∈ A, Q * a + vp = v := by
  unfold liftSet; simp [Finset.mem_image]

/-- The identity `t (Q a + vp) = a (Q t) + vp t`. -/
lemma lift_identity (Q vp a : ℕ) (t : ℝ) :
    t * ((Q * a + vp : ℕ) : ℝ) = (a : ℝ) * ((Q : ℝ) * t) + (vp : ℝ) * t := by
  push_cast; ring

lemma diff_dvd_diffProd {A : Finset ℕ} {a a' : ℕ} (ha : a ∈ A) (ha' : a' ∈ A) (h : a < a') :
    (a' - a) ∣ diffProd A := by
  unfold diffProd
  exact Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => x.2 - x.1)
    (by simp [Finset.mem_filter, Finset.mem_product, ha, ha', h] :
      (a, a') ∈ (A ×ˢ A).filter (fun x => x.1 < x.2))

lemma lift_pair {vp : ℕ} (hvp : vp.Prime) {A P : Finset ℕ} (hA : ∀ a ∈ A, ¬ vp ∣ a) {Q : ℕ}
    (hQ : QCond vp A P Q) {a a' : ℕ} (ha : a ∈ A) (ha' : a' ∈ A) (hlt : a < a') :
    Nat.Coprime (Q * a + vp) (Q * a' + vp) := by
  obtain ⟨hQ0, -, hQvp, hQd⟩ := hQ
  refine Nat.coprime_of_dvd ?_
  intro ℓ hℓ h1 h2
  have hdiff : ℓ ∣ Q * (a' - a) := by
    have e : Q * a' + vp - (Q * a + vp) = Q * (a' - a) := by
      rw [Nat.mul_sub]; have := Nat.mul_le_mul_left Q hlt.le; omega
    rw [← e]; exact Nat.dvd_sub h2 h1
  by_cases hlQ : ℓ ∣ Q
  · have : ℓ ∣ vp := by
      have h3 : ℓ ∣ Q * a := Dvd.dvd.mul_right hlQ a
      exact (Nat.dvd_add_right h3).mp h1
    have : ℓ = vp := (Nat.prime_dvd_prime_iff_eq hℓ hvp).mp this
    exact hQvp (this ▸ hlQ)
  · have hl2 : ℓ ∣ a' - a := (hℓ.dvd_mul.mp hdiff).resolve_left hlQ
    by_cases hlv : ℓ = vp
    · subst hlv
      have h3 : ℓ ∣ Q * a := (Nat.dvd_add_left (dvd_refl ℓ)).mp h1
      rcases hℓ.dvd_mul.mp h3 with h | h
      · exact hlQ h
      · exact hA a ha h
    · exact hlQ (hQd ℓ hℓ hlv (Dvd.dvd.mul_right (hl2.trans (diff_dvd_diffProd ha ha' hlt)) _))

lemma lift_P_pair {vp : ℕ} (hvp : vp.Prime) {A P : Finset ℕ} (hP : ∀ p ∈ P, ¬ vp ∣ p) {Q : ℕ}
    (hQ : QCond vp A P Q) {p a : ℕ} (hp : p ∈ P) (_ha : a ∈ A) :
    Nat.Coprime p (Q * a + vp) := by
  obtain ⟨hQ0, -, hQvp, hQd⟩ := hQ
  refine Nat.coprime_of_dvd ?_
  intro ℓ hℓ h1 h2
  have hlv : ℓ ≠ vp := fun h => hP p hp (h ▸ h1)
  have hlQ : ℓ ∣ Q := hQd ℓ hℓ hlv (Dvd.dvd.mul_left (h1.trans (Finset.dvd_prod_of_mem _ hp)) _)
  have h3 : ℓ ∣ Q * a := Dvd.dvd.mul_right hlQ a
  have : ℓ ∣ vp := (Nat.dvd_add_right h3).mp h2
  exact hlv ((Nat.prime_dvd_prime_iff_eq hℓ hvp).mp this)

/-- **Lemma (lifting with offset).**  Let `vp` be a prime, `A` a finite set of positive integers with
no multiple of `vp`, `P` a finite set of pairwise coprime positive integers with no multiple of
`vp`, and `Q` as in `QCond`.  Then `P ∪ {Q a + vp : a ∈ A}` is pairwise coprime. -/
theorem liftm {vp : ℕ} (hvp : vp.Prime) {A P : Finset ℕ} (hA : ∀ a ∈ A, ¬ vp ∣ a)
    (hP : ∀ p ∈ P, ¬ vp ∣ p) (hPc : PairCop P) {Q : ℕ} (hQ : QCond vp A P Q) :
    PairCop (P ∪ liftSet Q vp A) := by
  intro x hx y hy hxy
  rw [Finset.mem_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hPc x hx y hy hxy
  · obtain ⟨a, ha, rfl⟩ := mem_liftSet.mp hy
    exact lift_P_pair hvp hP hQ hx ha
  · obtain ⟨a, ha, rfl⟩ := mem_liftSet.mp hx
    exact (lift_P_pair hvp hP hQ hy ha).symm
  · obtain ⟨a, ha, rfl⟩ := mem_liftSet.mp hx
    obtain ⟨a', ha', rfl⟩ := mem_liftSet.mp hy
    rcases lt_trichotomy a a' with h | h | h
    · exact lift_pair hvp hA hQ ha ha' h
    · exact absurd (by rw [h]) hxy
    · exact (lift_pair hvp hA hQ ha' ha h).symm

/-- Distinct elements of `A` give distinct lifted speeds. -/
lemma liftSet_card {vp Q : ℕ} (hQ : 0 < Q) (A : Finset ℕ) :
    (liftSet Q vp A).card = A.card := by
  unfold liftSet
  refine Finset.card_image_of_injective _ ?_
  intro a b h
  simp only at h
  exact Nat.eq_of_mul_eq_mul_left hQ (by omega)

/-! ### An explicit computable `Q` -/

/-- An explicit `Q`: `2^s` times the `vp`-free part of `∏_{a<a'} (a'-a) * ∏_{p∈P} p`. -/
def liftQ (vp : ℕ) (A P : Finset ℕ) (s : ℕ) : ℕ :=
  2 ^ s * ((diffProd A * ∏ p ∈ P, p) / vp ^ ((diffProd A * ∏ p ∈ P, p).factorization vp))

lemma diffProd_pos (A : Finset ℕ) : 0 < diffProd A := by
  unfold diffProd
  refine Finset.prod_pos ?_
  intro x hx
  simp only [Finset.mem_filter] at hx
  omega

lemma liftQ_cond {vp : ℕ} (hvp : vp.Prime) (hodd : vp ≠ 2) {A P : Finset ℕ}
    (hPpos : ∀ p ∈ P, 0 < p) {s : ℕ} (hs : ∀ p ∈ P, p < 2 ^ s) :
    QCond vp A P (liftQ vp A P s) := by
  have hn0 : diffProd A * ∏ p ∈ P, p ≠ 0 :=
    (Nat.mul_pos (diffProd_pos A) (Finset.prod_pos hPpos)).ne'
  set n := diffProd A * ∏ p ∈ P, p with hn
  set c := n / vp ^ (n.factorization vp) with hc
  have hcop : Nat.Coprime vp c := Nat.coprime_ordCompl hvp hn0
  have hnc : vp ^ (n.factorization vp) * c = n := Nat.ordProj_mul_ordCompl_eq_self n vp
  have hcpos : 0 < c := Nat.pos_of_ne_zero (fun h => by
    rw [h] at hnc; simp at hnc; exact hn0 hnc.symm)
  have h2s : 0 < 2 ^ s := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos h2s hcpos
  · intro p hp
    calc p < 2 ^ s := hs p hp
      _ ≤ 2 ^ s * c := Nat.le_mul_of_pos_right _ hcpos
  · intro hdvd
    rcases hvp.dvd_mul.mp hdvd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hvp Nat.prime_two).mp (hvp.dvd_of_dvd_pow h)
      exact hodd this
    · have : vp ∣ Nat.gcd vp c := Nat.dvd_gcd (dvd_refl _) h
      rw [hcop] at this
      exact hvp.one_lt.ne' (Nat.dvd_one.mp this)
  · intro ℓ hℓ hlv hl
    refine Dvd.dvd.mul_left ?_ _
    show ℓ ∣ c
    have hl' : ℓ ∣ vp ^ (n.factorization vp) * c := by rw [hnc]; exact hl
    rcases hℓ.dvd_mul.mp hl' with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ hvp).mp (hℓ.dvd_of_dvd_pow h)) hlv
    · exact h

/-- For every bound there is a valid explicit `Q` above it. -/
lemma exists_liftQ_ge {vp : ℕ} (hvp : vp.Prime) (hodd : vp ≠ 2) {A P : Finset ℕ}
    (hPpos : ∀ p ∈ P, 0 < p) (B : ℕ) :
    ∃ s, QCond vp A P (liftQ vp A P s) ∧ B ≤ liftQ vp A P s := by
  have hn0 : diffProd A * ∏ p ∈ P, p ≠ 0 :=
    (Nat.mul_pos (diffProd_pos A) (Finset.prod_pos hPpos)).ne'
  set n := diffProd A * ∏ p ∈ P, p with hn
  set c := n / vp ^ (n.factorization vp) with hc
  have hnc : vp ^ (n.factorization vp) * c = n := Nat.ordProj_mul_ordCompl_eq_self n vp
  have hcpos : 0 < c := Nat.pos_of_ne_zero (fun h => by
    rw [h] at hnc; simp at hnc; exact hn0 hnc.symm)
  refine ⟨B + P.sup id + 1, liftQ_cond hvp hodd hPpos ?_, ?_⟩
  · intro p hp
    have h1 : p ≤ P.sup id := Finset.le_sup (f := id) hp
    have h2 : B + P.sup id + 1 < 2 ^ (B + P.sup id + 1) := Nat.lt_two_pow_self
    omega
  · have h2 : B + P.sup id + 1 < 2 ^ (B + P.sup id + 1) := Nat.lt_two_pow_self
    show B ≤ 2 ^ (B + P.sup id + 1) * c
    have : 2 ^ (B + P.sup id + 1) ≤ 2 ^ (B + P.sup id + 1) * c :=
      Nat.le_mul_of_pos_right _ hcpos
    omega

/-! ### Real-variable facts about `dist1` -/

lemma dist1_lip (x y : ℝ) : dist1 x ≤ dist1 y + |x - y| := by
  have h := round_le x (round y)
  have : |x - (round y : ℝ)| ≤ |x - y| + |y - round y| := by
    calc |x - (round y : ℝ)| = |(x - y) + (y - round y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  unfold dist1; linarith

lemma lonely_mono {V : Finset ℕ} {δ δ' : ℝ} (h : δ ≤ δ') (hl : Lonely V δ') : Lonely V δ := by
  obtain ⟨t, ht⟩ := hl
  exact ⟨t, fun v hv => h.trans (ht v hv)⟩

/-! ### Pinning certificates and the transfer lemma -/

/-- A pinning certificate for `(δY, δN)` with precision `η`:  `vp` an odd prime, `r` an integer and
`P` a finite set of pairwise coprime positive integers none divisible by `vp`, such that
(P1) `dist1 (p r / vp) > δY` for `p ∈ P`, and
(P2) every real `t` with `dist1 (p t) ≥ δN` for all `p ∈ P` is within `η` of `(1/vp) ℤ`. -/
structure Cert (δY δN η : ℝ) (P : Finset ℕ) (vp : ℕ) (r : ℤ) : Prop where
  prime : vp.Prime
  odd : vp ≠ 2
  pos : ∀ p ∈ P, 0 < p
  cop : PairCop P
  nd : ∀ p ∈ P, ¬ vp ∣ p
  P1 : ∀ p ∈ P, δY < dist1 ((p : ℝ) * r / vp)
  P2 : ∀ t : ℝ, (∀ p ∈ P, δN ≤ dist1 (t * p)) → ∃ k : ℤ, |t - k / vp| ≤ η

/-- **Transfer, part (a).**  If `A` is lonely at `δY + μ`, `Q ≥ vp / (2 μ)` and
`Q ≥ p / (2 (dist(p r / vp) - δY))` for `p ∈ P` (written without division), then `P ∪ {Q a + vp}`
is lonely at `δY`. -/
theorem transfer_complete {vp : ℕ} (hvp : 0 < vp) {A P : Finset ℕ} {δY μ : ℝ} {r : ℤ} {Q : ℕ}
    (hQ : 0 < Q) (hQμ : (vp : ℝ) ≤ 2 * Q * μ)
    (hQP : ∀ p ∈ P, (p : ℝ) ≤ 2 * Q * (dist1 ((p : ℝ) * r / vp) - δY))
    (hA : Lonely A (δY + μ)) : Lonely (P ∪ liftSet Q vp A) δY := by
  obtain ⟨y0, hy0⟩ := hA
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hvr : (0 : ℝ) < vp := by exact_mod_cast hvp
  set k : ℤ := round ((Q : ℝ) * r / vp - y0) with hk
  set t : ℝ := (y0 + k) / Q with ht
  have hθ : |t - r / vp| ≤ 1 / (2 * Q) := by
    have e : t - r / vp = ((k : ℝ) - ((Q : ℝ) * r / vp - y0)) / Q := by
      rw [ht]; field_simp; ring
    rw [e, abs_div, abs_of_pos hQr, div_le_div_iff₀ hQr (by positivity)]
    have := abs_sub_round ((Q : ℝ) * r / vp - y0)
    rw [← hk] at this
    rw [abs_sub_comm] at this
    nlinarith [abs_nonneg ((k : ℝ) - ((Q : ℝ) * r / vp - y0))]
  refine ⟨t, ?_⟩
  intro v hv
  rw [Finset.mem_union] at hv
  rcases hv with hv | hv
  · have hp := hQP v hv
    have e1 : t * v = (v : ℝ) * r / vp + v * (t - r / vp) := by field_simp; ring
    have l1 := dist1_lip ((v : ℝ) * r / vp) (t * v)
    have e2 : |(v : ℝ) * r / vp - t * v| = v * |t - r / vp| := by
      rw [e1]
      have : (v : ℝ) * r / vp - ((v : ℝ) * r / vp + v * (t - r / vp)) = -(v * (t - r / vp)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ v)]
    have e3 : (v : ℝ) * |t - r / vp| ≤ v * (1 / (2 * Q)) :=
      mul_le_mul_of_nonneg_left hθ (by positivity)
    have e4 : (v : ℝ) * (1 / (2 * Q)) ≤ dist1 ((v : ℝ) * r / vp) - δY := by
      rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  · obtain ⟨a, ha, rfl⟩ := mem_liftSet.mp hv
    have hid : t * ((Q * a + vp : ℕ) : ℝ) =
        ((a : ℝ) * y0 + vp * (t - r / vp)) + ((a * k + r : ℤ) : ℝ) := by
      push_cast
      have : (Q : ℝ) * t = y0 + k := by rw [ht]; field_simp
      have h2 : (vp : ℝ) * (r / vp) = r := by field_simp
      calc t * (Q * a + vp) = a * (Q * t) + vp * t := by ring
        _ = a * (y0 + k) + vp * t := by rw [this]
        _ = _ := by rw [mul_sub, h2]; ring
    rw [hid, dist1_add_int]
    have l1 := dist1_lip ((a : ℝ) * y0) ((a : ℝ) * y0 + vp * (t - r / vp))
    have e5 : |(a : ℝ) * y0 - ((a : ℝ) * y0 + vp * (t - r / vp))| ≤ μ := by
      rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos hvr]
      calc (vp : ℝ) * |t - r / vp| ≤ vp * (1 / (2 * Q)) :=
            mul_le_mul_of_nonneg_left hθ hvr.le
        _ ≤ μ := by
          rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have := hy0 a ha
    rw [mul_comm] at this
    linarith

/-- **Transfer, part (b).**  If the lifted set is lonely at `δN` and `P` pins the time as in (P2),
then `A` is lonely at `δN - vp η`. -/
theorem transfer_sound {vp : ℕ} (hvp : 0 < vp) {A P : Finset ℕ} {δN η : ℝ} {Q : ℕ}
    (hP2 : ∀ t : ℝ, (∀ p ∈ P, δN ≤ dist1 (t * p)) → ∃ k : ℤ, |t - k / vp| ≤ η)
    (hV : Lonely (P ∪ liftSet Q vp A) δN) : Lonely A (δN - vp * η) := by
  obtain ⟨t, ht⟩ := hV
  have hvr : (0 : ℝ) < vp := by exact_mod_cast hvp
  obtain ⟨k, hk⟩ := hP2 t (fun p hp => ht p (Finset.mem_union_left _ hp))
  refine ⟨(Q : ℝ) * t, ?_⟩
  intro a ha
  have h1 := ht _ (Finset.mem_union_right _ (mem_liftSet.mpr ⟨a, ha, rfl⟩))
  rw [lift_identity] at h1
  have e : (a : ℝ) * (Q * t) + vp * t = ((a : ℝ) * (Q * t) + vp * (t - k / vp)) + k := by
    field_simp; ring
  rw [e, dist1_add_int] at h1
  have l1 := dist1_lip ((a : ℝ) * (Q * t) + vp * (t - k / vp)) ((a : ℝ) * (Q * t))
  have e5 : |(a : ℝ) * (Q * t) + vp * (t - k / vp) - (a : ℝ) * (Q * t)| ≤ vp * η := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hvr]
    exact mul_le_mul_of_nonneg_left hk hvr.le
  rw [mul_comm ((Q : ℝ) * t)]
  linarith


/-! ### Deciding the pinning conditions (P1), (P2) for a concrete finite `P`

(P1) is a residue computation.  (P2) is verified by a grid argument: split `[0,1]` into `N` cells
`[j/N, (j+1)/N]`; the condition holds as soon as every cell is either *excluded* (some `p ∈ P` has a
whole window `(k - δN, k + δN)` around an integer containing the image of the cell under `t ↦ p t`)
or *near* (the image of the cell under `t ↦ vp t` lies within `c/d` of an integer).  Both tests are
exact natural-number comparisons, so they can be run by the kernel with `decide +kernel`.  Here
`δN = a/b` and the precision is `η = c/(d vp)`. -/

/-- The integer nearest to the midpoint of `p [j/N, (j+1)/N]`. -/
def kOf (p j N : ℕ) : ℕ := (2 * p * j + p + N) / (2 * N)

/-- Cell `j` is excluded by some `p ∈ P` for the threshold `a/b`. -/
def CellExcl (P : Finset ℕ) (a b N j : ℕ) : Prop :=
  ∃ p ∈ P, kOf p j N * N * b < p * j * b + a * N ∧ p * (j + 1) * b < kOf p j N * N * b + a * N

/-- Cell `j` is near `(1/vp) ℤ` up to `c/(d vp)`. -/
def CellNear (vp c d N j : ℕ) : Prop :=
  ∃ k ∈ Finset.range (vp + 1), k * N * d ≤ vp * j * d + c * N ∧ vp * (j + 1) * d ≤ k * N * d + c * N

instance (P : Finset ℕ) (a b N j : ℕ) : Decidable (CellExcl P a b N j) := by
  unfold CellExcl; infer_instance

instance (vp c d N j : ℕ) : Decidable (CellNear vp c d N j) := by
  unfold CellNear; infer_instance

instance (P : Finset ℕ) : Decidable (PairCop P) := by
  unfold PairCop; infer_instance

/-- The Boolean grid check of (P2). -/
def cellsCheck (P : Finset ℕ) (vp a b c d N : ℕ) : Bool :=
  (List.range N).all fun j => decide (CellExcl P a b N j) || decide (CellNear vp c d N j)

lemma dist1_le_abs_sub (x : ℝ) (k : ℤ) : dist1 x ≤ |x - k| := round_le x k

/-- Soundness of the grid check: (P2) holds with `δN = a/b` and `η = c/(d vp)`. -/
theorem p2_of_cells {P : Finset ℕ} {vp a b c d N : ℕ} (hvp : 0 < vp) (hb : 0 < b) (hd : 0 < d)
    (hN : 0 < N) (h : cellsCheck P vp a b c d N = true) :
    ∀ t : ℝ, (∀ p ∈ P, (a : ℝ) / b ≤ dist1 (t * p)) → ∃ k : ℤ, |t - k / vp| ≤ (c : ℝ) / (d * vp) := by
  intro t ht
  have hcell : ∀ j, j < N → CellExcl P a b N j ∨ CellNear vp c d N j := by
    intro j hj
    have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simpa [Bool.or_eq_true, decide_eq_true_eq] using this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hvr : (0 : ℝ) < vp := by exact_mod_cast hvp
  set t' : ℝ := Int.fract t with ht'
  have ht'0 : 0 ≤ t' := Int.fract_nonneg t
  have ht'1 : t' < 1 := Int.fract_lt_one t
  have htt : t = t' + (⌊t⌋ : ℤ) := (Int.fract_add_floor t).symm
  set j : ℕ := ⌊t' * N⌋₊ with hj
  have hjN : j < N := by
    rw [hj, Nat.floor_lt (by positivity)]
    nlinarith
  have hj1 : (j : ℝ) ≤ t' * N := Nat.floor_le (by positivity)
  have hj2 : t' * N < j + 1 := Nat.lt_floor_add_one _
  have hd' : ∀ p : ℕ, dist1 (t * p) = dist1 (t' * p) := by
    intro p
    have : t * p = t' * p + ((⌊t⌋ * p : ℤ) : ℝ) := by
      push_cast; linear_combination (p : ℝ) * htt
    rw [this, dist1_add_int]
  rcases hcell j hjN with ⟨p, hp, h1, h2⟩ | ⟨k, hk, h1, h2⟩
  · exfalso
    have hp' := ht p hp
    rw [hd'] at hp'
    set k := kOf p j N with hkdef
    have c1 : ((k : ℝ) * N * b) < p * j * b + a * N := by exact_mod_cast h1
    have c2 : (p : ℝ) * (j + 1) * b < k * N * b + a * N := by exact_mod_cast h2
    have hpr : (0 : ℝ) ≤ p := by positivity
    have m1 : (p : ℝ) * j ≤ p * (t' * N) := mul_le_mul_of_nonneg_left hj1 hpr
    have m2 : (p : ℝ) * (t' * N) ≤ p * (j + 1) := mul_le_mul_of_nonneg_left hj2.le hpr
    have hx1 : -(a : ℝ) * N < (t' * p - k) * b * N := by nlinarith
    have hx2 : (t' * p - k) * b * N < a * N := by nlinarith
    have hlo : -(a : ℝ) < (t' * p - k) * b := by
      by_contra hcon; push Not at hcon; nlinarith
    have hhi : (t' * p - k) * b < a := by
      by_contra hcon; push Not at hcon; nlinarith
    have habs : |t' * p - k| < (a : ℝ) / b := by
      refine abs_lt.mpr ⟨?_, ?_⟩
      · rw [← neg_div, div_lt_iff₀ hbr]; linarith
      · rw [lt_div_iff₀ hbr]; linarith
    have := dist1_le_abs_sub (t' * p) (k : ℤ)
    push_cast at this
    linarith
  · refine ⟨(k : ℤ) + vp * ⌊t⌋, ?_⟩
    have e : t - (((k : ℤ) + vp * ⌊t⌋ : ℤ) : ℝ) / vp = t' - k / vp := by
      push_cast; field_simp; linear_combination (vp : ℝ) * htt
    rw [e]
    have c1 : (k : ℝ) * N * d ≤ vp * j * d + c * N := by exact_mod_cast h1
    have c2 : (vp : ℝ) * (j + 1) * d ≤ k * N * d + c * N := by exact_mod_cast h2
    have m1 : (vp : ℝ) * j ≤ vp * (t' * N) := mul_le_mul_of_nonneg_left hj1 hvr.le
    have m2 : (vp : ℝ) * (t' * N) ≤ vp * (j + 1) := mul_le_mul_of_nonneg_left hj2.le hvr.le
    have hlo : -(c : ℝ) ≤ (vp * t' - k) * d := by
      by_contra hcon; push Not at hcon; nlinarith
    have hhi : (vp * t' - k) * d ≤ c := by
      by_contra hcon; push Not at hcon; nlinarith
    have e2 : t' - (k : ℝ) / vp = (vp * t' - k) / vp := by field_simp
    rw [e2, abs_div, abs_of_pos hvr, div_le_div_iff₀ hvr (by positivity)]
    have h3 : |((vp : ℝ) * t' - k) * d| ≤ c := abs_le.mpr ⟨hlo, hhi⟩
    rw [abs_mul, abs_of_pos hdr] at h3
    nlinarith

/-- (P1) as a natural-number test. -/
def P1Check (P : Finset ℕ) (vp r aY bY : ℕ) : Prop :=
  ∀ p ∈ P, aY * vp < min ((p * r) % vp) (vp - (p * r) % vp) * bY

instance (P : Finset ℕ) (vp r aY bY : ℕ) : Decidable (P1Check P vp r aY bY) := by
  unfold P1Check; infer_instance

lemma dist1_nat_div (m n : ℕ) (hn : 0 < n) :
    dist1 ((m : ℝ) / n) = ((min (m % n) (n - m % n) : ℕ) : ℝ) / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [dist1_eq_min, Int.fract_div_natCast_eq_div_natCast_mod]
  have hlt : m % n < n := Nat.mod_lt _ hn
  have e : (1 : ℝ) - ((m % n : ℕ) : ℝ) / n = ((n - m % n : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hlt.le]; field_simp
  rw [Nat.cast_min, ← min_div_div_right hnr.le, e]

lemma p1_of_check {P : Finset ℕ} {vp r aY bY : ℕ} (hvp : 0 < vp) (hb : 0 < bY)
    (h : P1Check P vp r aY bY) : ∀ p ∈ P, (aY : ℝ) / bY < dist1 ((p : ℝ) * (r : ℤ) / vp) := by
  intro p hp
  have hvr : (0 : ℝ) < vp := by exact_mod_cast hvp
  have hbr : (0 : ℝ) < bY := by exact_mod_cast hb
  have e : (p : ℝ) * ((r : ℤ) : ℝ) / vp = ((p * r : ℕ) : ℝ) / vp := by push_cast; ring
  rw [e, dist1_nat_div _ _ hvp, div_lt_div_iff₀ hbr hvr]
  have := h p hp
  exact_mod_cast this

/-- Assemble a certificate from decidable checks.  `(r : ℕ)` is the residue, the thresholds are
`δY = aY/bY`, `δN = aN/bN`, and the precision is `η = c/(d vp)`. -/
theorem cert_of_checks {P : Finset ℕ} {vp r aY bY aN bN c d N : ℕ} (hprime : vp.Prime)
    (hodd : vp ≠ 2) (hpos : ∀ p ∈ P, 0 < p) (hcop : PairCop P) (hnd : ∀ p ∈ P, ¬ vp ∣ p)
    (hbY : 0 < bY) (hbN : 0 < bN) (hd : 0 < d) (hN : 0 < N) (hP1 : P1Check P vp r aY bY)
    (hcells : cellsCheck P vp aN bN c d N = true) :
    Cert ((aY : ℝ) / bY) ((aN : ℝ) / bN) ((c : ℝ) / (d * vp)) P vp (r : ℤ) :=
  { prime := hprime, odd := hodd, pos := hpos, cop := hcop, nd := hnd
    P1 := p1_of_check hprime.pos hbY hP1
    P2 := p2_of_cells hprime.pos hbN hd hN hcells }

/-! ### Kernel-checked certificate instances (Table "Pinning certificates")

Each instance is assembled by `cert_of_checks`; pairwise coprimality, (P1) and `ϖ ∤ p` are checked
by `decide`, the grid check of (P2) by `decide +kernel`.  The precision is stated as `ϖ η = c/d`. -/

/-- Row `δ = 3/8`: `ϖ = 11`, `r = 3`, `P = {2, 13, 31}`, `ϖ η = 1/10` (grid `N = 1000`). -/
theorem cert_3_8 :
    Cert ((3 : ℕ) / (8 : ℕ) : ℝ) ((3 : ℕ) / (8 : ℕ) : ℝ) ((1 : ℕ) / ((10 : ℕ) * (11 : ℕ)) : ℝ)
      {2, 13, 31} 11 (3 : ℕ) :=
  cert_of_checks (N := 1000) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)

/-- Gap row `(δY, δN) = (17/40, 3/10)`: `ϖ = 23`, `r = 10`, `P = {24, 31, 47, 61, 107, 137, 139}`,
`ϖ η = 47/2000` (grid `N = 5000`). -/
theorem cert_gap :
    Cert ((17 : ℕ) / (40 : ℕ) : ℝ) ((3 : ℕ) / (10 : ℕ) : ℝ) ((47 : ℕ) / ((2000 : ℕ) * (23 : ℕ)) : ℝ)
      {24, 31, 47, 61, 107, 137, 139} 23 (10 : ℕ) :=
  cert_of_checks (N := 5000) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)

#print axioms cert_3_8
#print axioms cert_gap

/-- Row `δ = 1/3`: `ϖ = 23`, `r = 10`, `ϖ η = 1/15` (grid `N = 2000`). -/
theorem cert_1_3 :
    Cert ((1 : ℕ) / (3 : ℕ) : ℝ) ((1 : ℕ) / (3 : ℕ) : ℝ) ((1 : ℕ) / ((15 : ℕ) * (23 : ℕ)) : ℝ)
      {6, 29, 31, 47} 23 (10 : ℕ) :=
  cert_of_checks (N := 2000) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Row `δ = 3/10`: `ϖ = 19`, `r = 9`, `ϖ η = 1/20` (grid `N = 1000`). -/
theorem cert_3_10 :
    Cert ((3 : ℕ) / (10 : ℕ) : ℝ) ((3 : ℕ) / (10 : ℕ) : ℝ) ((1 : ℕ) / ((20 : ℕ) * (19 : ℕ)) : ℝ)
      {12, 31, 37, 41, 43} 19 (9 : ℕ) :=
  cert_of_checks (N := 1000) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Row `δ = 1/4`: `ϖ = 17`, `r = 8`, `ϖ η = 1/30` (grid `N = 1000`). -/
theorem cert_1_4 :
    Cert ((1 : ℕ) / (4 : ℕ) : ℝ) ((1 : ℕ) / (4 : ℕ) : ℝ) ((1 : ℕ) / ((30 : ℕ) * (17 : ℕ)) : ℝ)
      {12, 29, 31, 37, 41, 61} 17 (8 : ℕ) :=
  cert_of_checks (N := 1000) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Row `δ = 1/5`: `ϖ = 43`, `r = 14`, `ϖ η = 1/40` (grid `N = 25000`). -/
theorem cert_1_5 :
    Cert ((1 : ℕ) / (5 : ℕ) : ℝ) ((1 : ℕ) / (5 : ℕ) : ℝ) ((1 : ℕ) / ((40 : ℕ) * (43 : ℕ)) : ℝ)
      {60, 73, 79, 97, 103, 109, 113, 127, 131, 137, 139, 149, 167, 173, 179, 199, 211, 223,
        229, 241} 43 (14 : ℕ) :=
  cert_of_checks (N := 25000) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Row `δ = 1/6`: `ϖ = 37`, `r = 12`, `ϖ η = 1/60` (grid `N = 4000`). -/
theorem cert_1_6 :
    Cert ((1 : ℕ) / (6 : ℕ) : ℝ) ((1 : ℕ) / (6 : ℕ) : ℝ) ((1 : ℕ) / ((60 : ℕ) * (37 : ℕ)) : ℝ)
      {60, 61, 67, 73, 79, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 181, 193, 199,
        211, 223, 227, 229, 233, 239, 251, 257, 263, 269, 283, 307} 37 (12 : ℕ) :=
  cert_of_checks (N := 4000) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel)

#print axioms cert_1_3
#print axioms cert_3_10
#print axioms cert_1_4
#print axioms cert_1_5
#print axioms cert_1_6

/-! ### Lemma (bases without multiples of `ϖ`), arithmetic form

In the constructions of Theorem "gap" and Proposition "oddgap2" of the note, `m_i = T κ s_i + 1`,
`L = ∏ m_i`, `c_i = M L / m_i` (with `M = K + 1`, resp. `M = 2`), `β_i = a_i κ s_i` and
`u = L + ∑ β_i c_i`, and every element of the set produced is `j g^e c` with `c ∈ {L, c_i, u}`,
`1 ≤ j ≤ K` and `g = K + 2` (resp. `j = 1`, `g = 3`).  Replacing `κ` by `ϖ κ` when `ϖ ∤ κ` keeps every
divisor of `κ` (`kappaAdj_spec`) and makes `ϖ ∣ κ`; then `L ≡ 1`, `c_i ≡ M`, `u ≡ 1 (mod ϖ)`
(`basem_residues`), so no element is divisible by `ϖ` once `j, g, M < ϖ` (`basem_not_dvd`).  That
the facts (G0)-(G5), (H1), (H2) survive the larger `κ` is a statement about the construction, which is
not formalised here. -/

/-- `κ ↦ ϖ κ` if `ϖ ∤ κ`. -/
def kappaAdj (vp κ : ℕ) : ℕ := if vp ∣ κ then κ else vp * κ

lemma kappaAdj_spec (vp κ : ℕ) (hvp : 0 < vp) :
    vp ∣ kappaAdj vp κ ∧ κ ∣ kappaAdj vp κ ∧ κ ≤ kappaAdj vp κ := by
  unfold kappaAdj
  split_ifs with h
  · exact ⟨h, dvd_refl _, le_refl _⟩
  · exact ⟨Dvd.intro κ rfl, Dvd.intro_left vp rfl, by nlinarith⟩

/-- `m_i = T κ s_i + 1`. -/
def bm (T κ : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ := T * κ * s i + 1
/-- `L = ∏_{i ∈ I} m_i`. -/
def bL (T κ : ℕ) (s : ℕ → ℕ) (I : Finset ℕ) : ℕ := ∏ i ∈ I, bm T κ s i
/-- `c_i = M L / m_i`. -/
def bc (M T κ : ℕ) (s : ℕ → ℕ) (I : Finset ℕ) (i : ℕ) : ℕ := M * bL T κ s I / bm T κ s i
/-- `u = L + ∑_i β_i c_i` with `β_i = a_i κ s_i`. -/
def bu (M T κ : ℕ) (s a : ℕ → ℕ) (I : Finset ℕ) : ℕ :=
  bL T κ s I + ∑ i ∈ I, a i * κ * s i * bc M T κ s I i

section basem
variable {vp T κ M : ℕ} {s a : ℕ → ℕ} {I : Finset ℕ}

lemma bm_cast (hκ : vp ∣ κ) (i : ℕ) : (bm T κ s i : ZMod vp) = 1 := by
  have h0 : (κ : ZMod vp) = 0 := (ZMod.natCast_eq_zero_iff κ vp).mpr hκ
  unfold bm; push_cast; rw [h0]; ring

lemma bL_cast (hκ : vp ∣ κ) : (bL T κ s I : ZMod vp) = 1 := by
  unfold bL; push_cast
  exact Finset.prod_eq_one (fun i _ => bm_cast hκ i)

lemma bc_mul (i : ℕ) (hi : i ∈ I) : bc M T κ s I i * bm T κ s i = M * bL T κ s I := by
  unfold bc
  exact Nat.div_mul_cancel (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hi) M)

lemma bc_cast (hκ : vp ∣ κ) (i : ℕ) (hi : i ∈ I) : (bc M T κ s I i : ZMod vp) = M := by
  have := congrArg (Nat.cast : ℕ → ZMod vp) (bc_mul (M := M) (T := T) (κ := κ) (s := s) i hi)
  push_cast at this
  rw [bm_cast hκ, bL_cast hκ, mul_one, mul_one] at this
  exact this

lemma bu_cast (hκ : vp ∣ κ) : (bu M T κ s a I : ZMod vp) = 1 := by
  have h0 : (κ : ZMod vp) = 0 := (ZMod.natCast_eq_zero_iff κ vp).mpr hκ
  unfold bu; push_cast
  rw [bL_cast hκ]
  simp [h0]

/-- **Lemma (bases without multiples of `ϖ`), residues.**  If `ϖ ∣ κ` then `L ≡ 1`, `c_i ≡ M` and
`u ≡ 1 (mod ϖ)`. -/
theorem basem_residues (hκ : vp ∣ κ) :
    (bL T κ s I : ZMod vp) = 1 ∧ (∀ i ∈ I, (bc M T κ s I i : ZMod vp) = M) ∧
      (bu M T κ s a I : ZMod vp) = 1 :=
  ⟨bL_cast hκ, fun i hi => bc_cast hκ i hi, bu_cast hκ⟩

lemma not_dvd_of_pos_lt {vp x : ℕ} (h0 : 0 < x) (h1 : x < vp) : ¬ vp ∣ x :=
  fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

/-- **Lemma (bases without multiples of `ϖ`).**  Let `ϖ` be a prime with `ϖ ∣ κ`, and let
`0 < j, g, M < ϖ`.  Then none of `j g^e L`, `j g^e c_i` (`i ∈ I`), `j g^e u` is divisible by `ϖ`.
For Theorem "gap" take `M = K + 1`, `g = K + 2`, `1 ≤ j ≤ K` (so `ϖ > g` suffices); for Proposition
"oddgap2" take `M = 2`, `g = 3`, `j = 1` (so `ϖ ≥ 5` suffices). -/
theorem basem_not_dvd (hvp : vp.Prime) (hκ : vp ∣ κ) {g j e : ℕ} (hM0 : 0 < M) (hMv : M < vp)
    (hg0 : 0 < g) (hgv : g < vp) (hj0 : 0 < j) (hjv : j < vp) :
    ¬ vp ∣ j * g ^ e * bL T κ s I ∧ (∀ i ∈ I, ¬ vp ∣ j * g ^ e * bc M T κ s I i) ∧
      ¬ vp ∣ j * g ^ e * bu M T κ s a I := by
  haveI := Fact.mk hvp
  have hj : (j : ZMod vp) ≠ 0 := fun h =>
    not_dvd_of_pos_lt hj0 hjv ((ZMod.natCast_eq_zero_iff j vp).mp h)
  have hg : (g : ZMod vp) ≠ 0 := fun h =>
    not_dvd_of_pos_lt hg0 hgv ((ZMod.natCast_eq_zero_iff g vp).mp h)
  have hM : (M : ZMod vp) ≠ 0 := fun h =>
    not_dvd_of_pos_lt hM0 hMv ((ZMod.natCast_eq_zero_iff M vp).mp h)
  have hjg : (j : ZMod vp) * (g : ZMod vp) ^ e ≠ 0 := mul_ne_zero hj (pow_ne_zero _ hg)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := (ZMod.natCast_eq_zero_iff _ vp).mpr h
    push_cast at this; rw [bL_cast hκ, mul_one] at this; exact hjg this
  · intro i hi h
    have := (ZMod.natCast_eq_zero_iff _ vp).mpr h
    push_cast at this; rw [bc_cast hκ i hi] at this; exact mul_ne_zero hjg hM this
  · intro h
    have := (ZMod.natCast_eq_zero_iff _ vp).mpr h
    push_cast at this; rw [bu_cast hκ, mul_one] at this; exact hjg this

end basem

/-! ### Theorem (pairwise coprime speeds below `3/8`), at the `Lonely` level

Given a certificate, a base set `A` without multiples of `ϖ` and `μ > 0`, an explicit `Q = liftQ`
gives a pairwise coprime set `V = P ∪ {Q a + ϖ}` with: `A` lonely at `δY + μ` ⇒ `V` lonely at `δY`,
and `V` lonely at `δN` ⇒ `A` lonely at `δN - ζ` (for `ϖ η ≤ ζ`).  Composed with a base reduction
producing the gap `(δY + μ, δN - ζ)` this is the theorem of the note; the base reduction (Theorem
"gap", Proposition "oddgap2") is not part of this file. -/

theorem coprimeall_reduction {δY δN η μ ζ : ℝ} {P : Finset ℕ} {vp : ℕ} {r : ℤ}
    (hC : Cert δY δN η P vp r) (hμ : 0 < μ) (hζ : (vp : ℝ) * η ≤ ζ)
    (A : Finset ℕ) (hA : ∀ a ∈ A, ¬ vp ∣ a) :
    ∃ s : ℕ, QCond vp A P (liftQ vp A P s) ∧ PairCop (P ∪ liftSet (liftQ vp A P s) vp A) ∧
      (Lonely A (δY + μ) → Lonely (P ∪ liftSet (liftQ vp A P s) vp A) δY) ∧
      (Lonely (P ∪ liftSet (liftQ vp A P s) vp A) δN → Lonely A (δN - ζ)) := by
  set B : ℕ := ⌈(vp : ℝ) / (2 * μ)⌉₊ +
    ∑ p ∈ P, ⌈(p : ℝ) / (2 * (dist1 ((p : ℝ) * r / vp) - δY))⌉₊ with hBdef
  obtain ⟨s, hQ, hB⟩ := exists_liftQ_ge hC.prime hC.odd hC.pos B
  set Q := liftQ vp A P s with hQdef
  have hBQ : (B : ℝ) ≤ Q := by exact_mod_cast hB
  refine ⟨s, hQ, liftm hC.prime hA hC.nd hC.cop hQ, ?_, ?_⟩
  · intro hAl
    refine transfer_complete (r := r) hC.prime.pos hQ.1 ?_ ?_ hAl
    · have h1 : (vp : ℝ) / (2 * μ) ≤ ⌈(vp : ℝ) / (2 * μ)⌉₊ := Nat.le_ceil _
      have h2 : (⌈(vp : ℝ) / (2 * μ)⌉₊ : ℝ) ≤ B := by
        rw [hBdef]; push_cast; linarith [Finset.sum_nonneg (fun p (_ : p ∈ P) =>
          (Nat.cast_nonneg ⌈(p : ℝ) / (2 * (dist1 ((p : ℝ) * r / vp) - δY))⌉₊ : (0 : ℝ) ≤ _))]
      rw [div_le_iff₀ (by positivity)] at h1
      have h3 : (⌈(vp : ℝ) / (2 * μ)⌉₊ : ℝ) * (2 * μ) ≤ Q * (2 * μ) :=
        mul_le_mul_of_nonneg_right (h2.trans hBQ) (by positivity)
      linarith
    · intro p hp
      have hpos : 0 < dist1 ((p : ℝ) * r / vp) - δY := sub_pos.mpr (hC.P1 p hp)
      have h1 : (p : ℝ) / (2 * (dist1 ((p : ℝ) * r / vp) - δY)) ≤
          ⌈(p : ℝ) / (2 * (dist1 ((p : ℝ) * r / vp) - δY))⌉₊ := Nat.le_ceil _
      have h2 : ⌈(p : ℝ) / (2 * (dist1 ((p : ℝ) * r / vp) - δY))⌉₊ ≤ B := by
        rw [hBdef]
        exact le_add_left (Finset.single_le_sum (f := fun p : ℕ =>
          ⌈(p : ℝ) /(2 * (dist1 ((p : ℝ) * r / vp) - δY))⌉₊) (fun _ _ => Nat.zero_le _) hp)
      have h2' : (⌈(p : ℝ) / (2 * (dist1 ((p : ℝ) * r / vp) - δY))⌉₊ : ℝ) ≤ Q :=
        (by exact_mod_cast h2 : (_ : ℝ) ≤ B).trans hBQ
      rw [div_le_iff₀ (by positivity)] at h1
      have h3 := mul_le_mul_of_nonneg_right h2' (by positivity :
        (0 : ℝ) ≤ 2 * (dist1 ((p : ℝ) * r / vp) - δY))
      linarith
  · intro hV
    exact lonely_mono (by linarith) (transfer_sound hC.prime.pos hC.P2 hV)

#print axioms basem_not_dvd
#print axioms coprimeall_reduction

/-- **Corollary (row `3/8`).**  For every base set `A` without multiples of `11` and `μ > 0` the
pairwise coprime set `V = {2, 13, 31} ∪ {Q a + 11}` satisfies: `A` lonely at `3/8 + μ` ⇒ `V` lonely
at `3/8`; `V` lonely at `3/8` ⇒ `A` lonely at `3/8 - 1/10`. -/
theorem coprime_3_8 (A : Finset ℕ) (hA : ∀ a ∈ A, ¬ 11 ∣ a) {μ : ℝ} (hμ : 0 < μ) :
    ∃ s : ℕ, PairCop ({2, 13, 31} ∪ liftSet (liftQ 11 A {2, 13, 31} s) 11 A) ∧
      (Lonely A (3 / 8 + μ) → Lonely ({2, 13, 31} ∪ liftSet (liftQ 11 A {2, 13, 31} s) 11 A) (3 / 8)) ∧
      (Lonely ({2, 13, 31} ∪ liftSet (liftQ 11 A {2, 13, 31} s) 11 A) (3 / 8) →
        Lonely A (3 / 8 - 1 / 10)) := by
  obtain ⟨s, -, h1, h2, h3⟩ :=
    coprimeall_reduction cert_3_8 hμ (ζ := 1 / 10) (by norm_num) A hA
  have e : ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 3 / 8 := by norm_num
  rw [e] at h2 h3
  exact ⟨s, h1, h2, h3⟩

/-- **Corollary (gap row).**  For every base set `A` without multiples of `23` and `μ > 0` the
pairwise coprime set `V = {24, 31, 47, 61, 107, 137, 139} ∪ {Q a + 23}` satisfies: `A` lonely at
`17/40 + μ` ⇒ `V` lonely at `17/40`; `V` lonely at `3/10` ⇒ `A` lonely at `3/10 - 47/2000`. -/
theorem coprime_gap (A : Finset ℕ) (hA : ∀ a ∈ A, ¬ 23 ∣ a) {μ : ℝ} (hμ : 0 < μ) :
    ∃ s : ℕ, PairCop ({24, 31, 47, 61, 107, 137, 139} ∪
        liftSet (liftQ 23 A {24, 31, 47, 61, 107, 137, 139} s) 23 A) ∧
      (Lonely A (17 / 40 + μ) → Lonely ({24, 31, 47, 61, 107, 137, 139} ∪
        liftSet (liftQ 23 A {24, 31, 47, 61, 107, 137, 139} s) 23 A) (17 / 40)) ∧
      (Lonely ({24, 31, 47, 61, 107, 137, 139} ∪
        liftSet (liftQ 23 A {24, 31, 47, 61, 107, 137, 139} s) 23 A) (3 / 10) →
        Lonely A (3 / 10 - 47 / 2000)) := by
  obtain ⟨s, -, h1, h2, h3⟩ :=
    coprimeall_reduction cert_gap hμ (ζ := 47 / 2000) (by norm_num) A hA
  have e1 : ((17 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) = 17 / 40 := by norm_num
  have e2 : ((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = 3 / 10 := by norm_num
  rw [e1] at h2
  rw [e2] at h3
  exact ⟨s, h1, h2, h3⟩

#print axioms coprime_3_8
#print axioms coprime_gap
#print axioms liftm
#print axioms transfer_complete
#print axioms transfer_sound
#print axioms cert_of_checks
#print axioms basem_residues

end LonelyNPCoprime
