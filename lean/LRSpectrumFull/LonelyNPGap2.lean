/-
# Inapproximability core of the gap theorem: offsets and the counting lemma

Second part of the formalisation of the long clock lemma and the gap proposition for `C`-systems
(`LonelyNPGap` has the clock lemma, the system `GSys`, completeness and soundness, the plain gap
proposition and the promise statement).  This file proves, in the notation of the paper:

* counting lemmas: `card_filter_range_mul`, `card_window`, `count_units`, `count_single`
  (the number of `j ∈ [0, E Q)` with `j n / (E Q)` within `θ` of an integer is at most
  `E (2 θ Q + 1)` when `n = E n'` and `n'` is coprime to `Q`);
* `OffData.offset_exists` : the lemma "admissible offsets exist" for a clause modulus `q` which is
  a product of one to three distinct primes in `(2C, M/2]` (a union bound over the patterns of
  agreement with the falsifying residue `r`, `C ≥ 8`, `M ≥ 128 C`);
* `CNFParams.cnf_gap` : from a 3-CNF formula (as `CNFData`) one gets a speed set `V` with
  `Sat ⇒ ML(V) = 1/M` and `¬ Sat ⇒ ML(V) < 1/(C M)`, with clause moduli not bounded by `M`.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap

open Finset LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPGap

namespace LonelyNPGap2

/-! ### Counting lemmas -/

/-- A `Q`-periodic predicate has `E` times as many solutions in `[0, E Q)` as in `[0, Q)`. -/
lemma card_filter_range_mul (Q E : ℕ) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ j, f (j + Q) ↔ f j) :
    ((range (E * Q)).filter f).card = E * ((range Q).filter f).card := by
  have hper : ∀ k j, f (j + k * Q) ↔ f j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih => intro j; rw [Nat.succ_mul, ← add_assoc, hf, ih]
  induction E with
  | zero => simp
  | succ E ih =>
    rw [Finset.card_filter, Finset.card_filter] at ih ⊢
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have : ∀ x, (if f (E * Q + x) then 1 else 0) = (if f x then 1 else 0) := by
      intro x
      have := hper E x
      by_cases hx : f x
      · simp [hx, (hper E x).2 hx |> fun h => by rwa [add_comm] at h]
      · have : ¬ f (E * Q + x) := by
          intro h; apply hx; rw [add_comm] at h; exact (hper E x).1 h
        simp [hx, this]
    simp only [this]; ring

/-- Number of points `w/Q`, `0 ≤ w < Q`, within `θ` of an integer. -/
lemma card_window (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) (hθ : 0 ≤ θ) :
    (((range Q).filter (fun w : ℕ => dist1 ((w : ℝ) / Q) < θ)).card : ℝ) ≤ 2 * θ * Q + 1 := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  set F := ⌊θ * Q⌋₊ with hF
  have hFle : (F : ℝ) ≤ θ * Q := Nat.floor_le (by positivity)
  have hsub : (range Q).filter (fun w : ℕ => dist1 ((w : ℝ) / Q) < θ) ⊆
      insert 0 (Finset.Icc 1 F ∪ (Finset.Icc 1 F).image (fun w : ℕ => Q - w)) := by
    intro w hw
    rw [Finset.mem_filter, Finset.mem_range] at hw
    obtain ⟨hwQ, hd⟩ := hw
    have hwr : (w : ℝ) < Q := by exact_mod_cast hwQ
    have hfr : Int.fract ((w : ℝ) / Q) = (w : ℝ) / Q :=
      Int.fract_eq_self.2 ⟨by positivity, by rw [div_lt_one hQr]; exact hwr⟩
    rw [dist1_eq_min, hfr] at hd
    rcases min_lt_iff.1 hd with h1 | h1
    · rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        rw [Finset.mem_Icc]
        refine ⟨h0, Nat.le_floor ?_⟩
        rw [div_lt_iff₀ hQr] at h1
        exact h1.le
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨Q - w, ?_, by omega⟩
      rw [Finset.mem_Icc]
      refine ⟨by omega, Nat.le_floor ?_⟩
      have : (1 : ℝ) - w / Q = ((Q - w : ℕ) : ℝ) / Q := by
        rw [Nat.cast_sub hwQ.le]; field_simp
      rw [this, div_lt_iff₀ hQr] at h1
      exact h1.le
  have hc := Finset.card_le_card hsub
  have h2 : (insert 0 (Finset.Icc 1 F ∪ (Finset.Icc 1 F).image (fun w : ℕ => Q - w))).card ≤ 1 + (F + F) := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h3 := Finset.card_union_le (Finset.Icc 1 F) ((Finset.Icc 1 F).image (fun w : ℕ => Q - w))
    have h4 : ((Finset.Icc 1 F).image (fun w : ℕ => Q - w)).card ≤ F := by
      refine Finset.card_image_le.trans ?_; simp
    have h5 : (Finset.Icc 1 F).card = F := by simp
    omega
  have h3 := hc.trans h2
  have : (((range Q).filter (fun w : ℕ => dist1 ((w : ℝ) / Q) < θ)).card : ℝ) ≤ 1 + (F + F) := by
    exact_mod_cast h3
  nlinarith

lemma dist1_nat_mod (a Q : ℕ) (hQ : 0 < Q) :
    dist1 ((a : ℝ) / Q) = dist1 (((a % Q : ℕ) : ℝ) / Q) := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h := Nat.mod_add_div a Q
  obtain ⟨k, hk⟩ : ∃ k, k = a / Q := ⟨_, rfl⟩
  rw [← hk] at h
  have h' : (a : ℝ) = ((a % Q : ℕ) : ℝ) + Q * (k : ℝ) := by exact_mod_cast h.symm
  have : (a : ℝ) / Q = ((a % Q : ℕ) : ℝ) / Q + ((k : ℤ) : ℝ) := by
    rw [h']; push_cast; field_simp
  rw [this, dist1_add_int]

/-- The count of times `j n / q` close to an integer, `q = E Q`, `n = E n'`, `n'` coprime to `Q`. -/
lemma count_units (E Q n' : ℕ) (hE : 0 < E) (hQ : 0 < Q) (hcop : Nat.Coprime n' Q) (θ : ℝ)
    (hθ : 0 ≤ θ) :
    (((range (E * Q)).filter
      (fun j : ℕ => dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < θ)).card : ℝ) ≤
      E * (2 * θ * Q + 1) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  have e1 : ∀ j : ℕ, ((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ) = ((j * n' : ℕ) : ℝ) / (Q : ℝ) := by
    intro j; push_cast; field_simp
  have hper : ∀ j : ℕ, (dist1 ((((j + Q) * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < θ) ↔
      (dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < θ) := by
    intro j
    rw [e1, e1]
    have : (((j + Q) * n' : ℕ) : ℝ) / (Q : ℝ) = ((j * n' : ℕ) : ℝ) / (Q : ℝ) + ((n' : ℤ) : ℝ) := by
      push_cast; field_simp
    rw [this, dist1_add_int]
  rw [card_filter_range_mul Q E _ hper, Nat.cast_mul]
  have key : ((range Q).filter
      (fun j : ℕ => dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < θ)).card ≤
      ((range Q).filter (fun w : ℕ => dist1 ((w : ℝ) / Q) < θ)).card := by
    apply Finset.card_le_card_of_injOn (fun ρ => (ρ * n') % Q)
    · intro ρ hρ
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hρ ⊢
      refine ⟨Nat.mod_lt _ hQ, ?_⟩
      rw [← dist1_nat_mod _ _ hQ, ← e1]; exact hρ.2
    · intro ρ hρ ρ' hρ' h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hρ hρ'
      have h1 : ρ * n' ≡ ρ' * n' [MOD Q] := h
      have h2 : ρ ≡ ρ' [MOD Q] := Nat.ModEq.cancel_right_of_coprime (by
        have := Nat.Coprime.gcd_eq_one hcop.symm; exact this) h1
      exact h2.eq_of_lt_of_lt hρ.1 hρ'.1
  have key' : (((range Q).filter
      (fun j : ℕ => dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < θ)).card : ℝ) ≤
      (((range Q).filter (fun w : ℕ => dist1 ((w : ℝ) / Q) < θ)).card : ℝ) := by exact_mod_cast key
  have := card_window Q hQ θ hθ
  have : (E : ℝ) * (((range Q).filter
      (fun j : ℕ => dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < θ)).card : ℝ) ≤
      E * (2 * θ * Q + 1) := mul_le_mul_of_nonneg_left (key'.trans this) hEr.le
  exact this

/-- If `θ ≤ 1/Q` the bad times are multiples of `Q`; there are `E` of them. -/
lemma count_single (E Q n' : ℕ) (hQ : 0 < Q) (hcop : Nat.Coprime n' Q) (θ : ℝ) (hθ : θ ≤ 1 / Q) :
    (range (E * Q)).filter
      (fun j : ℕ => dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < θ) ⊆
      (range (E * Q)).filter (fun j : ℕ => Q ∣ j) := by
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  by_contra hnd
  have hE : (E : ℝ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · exfalso; rw [h0] at hj; simp at hj
    · exact_mod_cast h0.ne'
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e1 : ((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ) = ((j * n' : ℕ) : ℝ) / (Q : ℝ) := by
    push_cast; field_simp
  rw [e1] at hj
  have hnd' : ¬ Q ∣ j * n' := fun h => hnd (hcop.symm.dvd_of_dvd_mul_right h)
  have key := dist1_ge_of_int ((j * n' : ℕ) : ℤ) Q hQ 1 (fun k => by
    apply Int.one_le_abs
    intro h0
    apply hnd'
    have : (Q : ℤ) ∣ ((j * n' : ℕ) : ℤ) := ⟨k, by linarith⟩
    exact_mod_cast this)
  have h2 := hj.2
  have : ((((j * n' : ℕ) : ℤ)) : ℝ) = ((j * n' : ℕ) : ℝ) := by push_cast; ring
  rw [this] at key
  push_cast at key h2
  linarith

lemma card_multiples (E Q : ℕ) (hQ : 0 < Q) : ((range (E * Q)).filter (fun j : ℕ => Q ∣ j)).card = E := by
  rw [card_filter_range_mul Q E _ (fun j => by simp)]
  have : (range Q).filter (fun j : ℕ => Q ∣ j) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
    · rintro rfl; exact ⟨hQ, dvd_zero _⟩
  rw [this]; simp

/-! ### The offset lemma: set-up -/

/-- Data of the offset lemma: `q = ∏ Pq` is a product of one to three distinct primes in `(2C, M/2]`,
coprime to `h`, and `r` is a residue with `r ≡ 1` or `2` modulo each prime. -/
structure OffData where
  C : ℕ
  M : ℕ
  h : ℕ
  Pq : Finset ℕ
  r : ℤ
  hC : 8 ≤ C
  hM : 128 * C ≤ M
  hh : 4 * C * (2 * C + 1) * M ≤ h
  hPp : ∀ p ∈ Pq, p.Prime
  hP2C : ∀ p ∈ Pq, 2 * C < p
  hPM : ∀ p ∈ Pq, 2 * p ≤ M
  hcard1 : 1 ≤ Pq.card
  hcard3 : Pq.card ≤ 3
  hcop : Nat.Coprime h (∏ p ∈ Pq, p)
  hr : ∀ p ∈ Pq, r ≡ 1 [ZMOD p] ∨ r ≡ 2 [ZMOD p]

namespace OffData
variable (D : OffData)

def q : ℕ := ∏ p ∈ D.Pq, p

/-- The set of primes at which `x` differs from `r`. -/
def Sx (x : ℤ) : Finset ℕ := D.Pq.filter (fun p => ¬ x ≡ D.r [ZMOD p])

lemma q_pos : 0 < D.q := Finset.prod_pos (fun p hp => (D.hPp p hp).pos)

lemma p_dvd_q (p : ℕ) (hp : p ∈ D.Pq) : p ∣ D.q := Finset.dvd_prod_of_mem _ hp

lemma three_le (p : ℕ) (hp : p ∈ D.Pq) : 17 ≤ p := by
  have := D.hP2C p hp; have := D.hC; omega

lemma h_ge : 2 * D.C * D.M < D.h := by
  have := D.hh
  have := D.hC
  have := D.hM
  have h2 : 0 < D.C * D.M := Nat.mul_pos (by omega) (by omega)
  have h3 : 0 ≤ D.C * D.C * D.M := Nat.zero_le _
  nlinarith

lemma not_dvd_h (p : ℕ) (hp : p ∈ D.Pq) : ¬ (p : ℤ) ∣ (D.h : ℤ) := by
  intro hd
  have h1 : p ∣ D.h := by exact_mod_cast hd
  have h2 : p ∣ ∏ p ∈ D.Pq, p := Finset.dvd_prod_of_mem _ hp
  have := Nat.eq_one_of_dvd_coprimes D.hcop h1 h2
  have := (D.hPp p hp).one_lt
  omega

lemma not_dvd_r (p : ℕ) (hp : p ∈ D.Pq) : ¬ (p : ℤ) ∣ D.r := by
  intro hd
  have h17 := D.three_le p hp
  rcases D.hr p hp with h | h
  · have h1 := Int.modEq_iff_dvd.1 h
    have h2 : (p : ℤ) ∣ 1 := by have := dvd_add h1 hd; simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h2
    omega
  · have h1 := Int.modEq_iff_dvd.1 h
    have h2 : (p : ℤ) ∣ 2 := by have := dvd_add h1 hd; simpa using this
    have := Int.le_of_dvd (by norm_num) h2
    omega

lemma pprime (p : ℕ) (hp : p ∈ D.Pq) : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 (D.hPp p hp)

/-- `p ∣ m` iff `x ≡ r (mod p)`, where `u = 1 + h m` and `u r ≡ x (mod q)`. -/
lemma dvd_m_iff (p : ℕ) (hp : p ∈ D.Pq) (x u m : ℤ) (hum : u = 1 + D.h * m)
    (hu2 : u * D.r ≡ x [ZMOD D.q]) : (p : ℤ) ∣ m ↔ x ≡ D.r [ZMOD p] := by
  have hpq : (p : ℤ) ∣ (D.q : ℤ) := by exact_mod_cast D.p_dvd_q p hp
  have h1 : (p : ℤ) ∣ x - u * D.r := dvd_trans hpq (Int.modEq_iff_dvd.1 hu2)
  have e : x - D.r = (x - u * D.r) + D.h * m * D.r := by rw [hum]; ring
  constructor
  · intro hm
    rw [Int.modEq_iff_dvd]
    have : (p : ℤ) ∣ x - D.r := by
      rw [e]; exact dvd_add h1 (Dvd.dvd.mul_right (Dvd.dvd.mul_left hm _) _)
    have := dvd_neg.2 this
    simpa using this
  · intro hx
    have h2 : (p : ℤ) ∣ D.r - x := Int.modEq_iff_dvd.1 hx
    have h3 : (p : ℤ) ∣ D.h * m * D.r := by
      have : (D.h : ℤ) * m * D.r = -(D.r - x) - (x - u * D.r) := by rw [hum]; ring
      rw [this]; exact dvd_sub (dvd_neg.2 h2) h1
    rcases (D.pprime p hp).dvd_or_dvd h3 with h4 | h4
    · rcases (D.pprime p hp).dvd_or_dvd h4 with h5 | h5
      · exact absurd h5 (D.not_dvd_h p hp)
      · exact h5
    · exact absurd h4 (D.not_dvd_r p hp)

/-- Two solutions with the same pattern of agreement with `r` are congruent modulo each prime. -/
lemma res_eq (p : ℕ) (hp : p ∈ D.Pq) (x x' : ℤ) (hx : x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p])
    (hx' : x' ≡ 1 [ZMOD p] ∨ x' ≡ 2 [ZMOD p]) (hS : x ≡ D.r [ZMOD p] ↔ x' ≡ D.r [ZMOD p]) :
    x ≡ x' [ZMOD p] := by
  have h17 := D.three_le p hp
  have hr := D.hr p hp
  have e1 : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
  have e2 : (2 : ℤ) % (p : ℤ) = 2 := Int.emod_eq_of_lt (by norm_num) (by omega)
  unfold Int.ModEq at hx hx' hS hr ⊢
  rw [e1, e2] at hx hx' hr
  generalize x % (p : ℤ) = a at *
  generalize x' % (p : ℤ) = b at *
  generalize D.r % (p : ℤ) = c at *
  omega

/-- Uniqueness of `u` modulo `h q` for a given pattern of agreement with `r`. -/
lemma uniq_u (x x' u u' : ℤ) (hx : ∀ p ∈ D.Pq, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p])
    (hx' : ∀ p ∈ D.Pq, x' ≡ 1 [ZMOD p] ∨ x' ≡ 2 [ZMOD p])
    (hS : ∀ p ∈ D.Pq, (x ≡ D.r [ZMOD p] ↔ x' ≡ D.r [ZMOD p]))
    (hu1 : u ≡ 1 [ZMOD D.h]) (hu1' : u' ≡ 1 [ZMOD D.h])
    (hu2 : u * D.r ≡ x [ZMOD D.q]) (hu2' : u' * D.r ≡ x' [ZMOD D.q]) :
    ((D.h * D.q : ℕ) : ℤ) ∣ u - u' := by
  have hpd : ∀ p ∈ D.Pq, (p : ℤ) ∣ u - u' := by
    intro p hpP
    have hpq : (p : ℤ) ∣ (D.q : ℤ) := by exact_mod_cast D.p_dvd_q p hpP
    have h1 : (p : ℤ) ∣ x - u * D.r := dvd_trans hpq (Int.modEq_iff_dvd.1 hu2)
    have h2 : (p : ℤ) ∣ x' - u' * D.r := dvd_trans hpq (Int.modEq_iff_dvd.1 hu2')
    have h3 : (p : ℤ) ∣ x' - x := Int.modEq_iff_dvd.1 (D.res_eq p hpP x x' (hx p hpP) (hx' p hpP) (hS p hpP))
    have h4 : (p : ℤ) ∣ (u - u') * D.r := by
      have : (u - u') * D.r = -(x - u * D.r) - (x' - x) + (x' - u' * D.r) := by ring
      rw [this]
      exact dvd_add (dvd_sub (dvd_neg.2 h1) h3) h2
    rcases (D.pprime p hpP).dvd_or_dvd h4 with h5 | h5
    · exact h5
    · exact absurd h5 (D.not_dvd_r p hpP)
  have hq : (D.q : ℤ) ∣ u - u' := by
    have : D.q ∣ (u - u').natAbs := by
      unfold OffData.q
      exact Finset.prod_primes_dvd (u - u').natAbs (fun p hp => (D.hPp p hp).prime)
        (fun p hp => Int.natCast_dvd.1 (hpd p hp))
    exact Int.natCast_dvd.2 this
  have hh : (D.h : ℤ) ∣ u - u' := by
    have h1 : u ≡ u' [ZMOD D.h] := hu1.trans hu1'.symm
    have := Int.modEq_iff_dvd.1 h1
    have := dvd_neg.2 this
    simpa using this
  have hc : IsCoprime (D.h : ℤ) (D.q : ℤ) := Nat.isCoprime_iff_coprime.2 D.hcop
  have := hc.mul_dvd hh hq
  exact_mod_cast this

/-- Reduction of a bad time to the counting set-up of `count_units`. -/
lemma reduce (x u : ℤ) (z : ℕ) (_hx : ∀ p ∈ D.Pq, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p])
    (hz1 : 1 ≤ z) (hz2 : z ≤ 2 * D.C) (hu1 : u ≡ 1 [ZMOD D.h]) (hu2 : u * D.r ≡ x [ZMOD D.q]) :
    ∃ E Q n' : ℕ, 0 < E ∧ 0 < Q ∧ D.q = E * Q ∧ Q = ∏ p ∈ D.Sx x, p ∧
      E = ∏ p ∈ D.Pq \ D.Sx x, p ∧ Nat.Coprime n' Q ∧
      ∀ j : ℕ, j < D.q →
        dist1 (((z : ℤ) * j * u : ℤ) / ((D.h * D.q : ℕ) : ℝ)) < 1 / (D.M : ℝ) →
        dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < 2 / (D.M : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, u = 1 + D.h * m := by
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hu1.symm
    exact ⟨m, by linarith⟩
  have hq0 := D.q_pos
  have hqz : (0 : ℤ) < D.q := by exact_mod_cast hq0
  set mn : ℕ := (m % (D.q : ℤ)).toNat with hmn
  have hmn' : (mn : ℤ) = m % (D.q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
  have hmnm : (mn : ℤ) ≡ m [ZMOD D.q] := by rw [hmn']; exact Int.mod_modEq m D.q
  set S := D.Sx x with hSdef
  have hSsub : S ⊆ D.Pq := Finset.filter_subset _ _
  have hprod : (∏ p ∈ D.Pq \ S, p) * (∏ p ∈ S, p) = D.q := Finset.prod_sdiff hSsub
  have hdm : ∀ p ∈ D.Pq, (p : ℤ) ∣ (mn : ℤ) ↔ (p : ℤ) ∣ m := by
    intro p hp
    have hpq : (p : ℤ) ∣ (D.q : ℤ) := by exact_mod_cast D.p_dvd_q p hp
    have h1 : (p : ℤ) ∣ m - mn := dvd_trans hpq (Int.modEq_iff_dvd.1 hmnm)
    constructor
    · intro h2; have := dvd_add h1 h2; simpa using this
    · intro h2; have := dvd_sub h2 h1; simpa using this
  have hEdvd : (∏ p ∈ D.Pq \ S, p) ∣ mn := by
    apply Finset.prod_primes_dvd mn (fun p hp => (D.hPp p (Finset.mem_sdiff.1 hp).1).prime)
    intro p hp
    obtain ⟨hpP, hpS⟩ := Finset.mem_sdiff.1 hp
    have hxr : x ≡ D.r [ZMOD p] := by
      by_contra hn
      exact hpS (Finset.mem_filter.2 ⟨hpP, hn⟩)
    have := (D.dvd_m_iff p hpP x u m hm hu2).2 hxr
    exact_mod_cast (hdm p hpP).2 this
  obtain ⟨k, hk⟩ := hEdvd
  set E := ∏ p ∈ D.Pq \ S, p with hE
  set Q := ∏ p ∈ S, p with hQ
  refine ⟨E, Q, z * k,
    Finset.prod_pos (fun p hp => (D.hPp p (Finset.mem_sdiff.1 hp).1).pos),
    Finset.prod_pos (fun p hp => (D.hPp p (hSsub hp)).pos), hprod.symm, rfl, rfl, ?_, ?_⟩
  · apply Nat.Coprime.prod_right
    intro p hp
    have hpP := hSsub hp
    have hpS := (Finset.mem_filter.1 hp).2
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (D.hPp p hpP)).2 ?_)
    intro hd
    rcases (Nat.Prime.dvd_mul (D.hPp p hpP)).1 hd with h1 | h1
    · have := Nat.le_of_dvd (by omega) h1
      have := D.hP2C p hpP
      omega
    · apply hpS
      have h2 : p ∣ mn := by rw [hk]; exact Dvd.dvd.mul_left h1 _
      have h3 : (p : ℤ) ∣ (mn : ℤ) := by exact_mod_cast h2
      exact (D.dvd_m_iff p hpP x u m hm hu2).1 ((hdm p hpP).1 h3)
  · intro j hj hd
    have hhr : (0 : ℝ) < D.h := by
      have := D.h_ge; have : 0 < D.h := by omega
      exact_mod_cast this
    have hqr : (0 : ℝ) < D.q := by exact_mod_cast hq0
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hmnm
    have htr : (m : ℝ) = mn + D.q * t := by
      have : m = mn + (D.q : ℤ) * t := by linarith
      exact_mod_cast this
    have hEQr : ((E * Q : ℕ) : ℝ) = D.q := by exact_mod_cast hprod
    have hmnk : (mn : ℝ) = E * k := by exact_mod_cast hk
    have hmR : (u : ℝ) = 1 + D.h * m := by exact_mod_cast hm
    have hMr : (0 : ℝ) < D.M := by have := D.hM; have := D.hC; exact_mod_cast (by omega : 0 < D.M)
    have e1 : ((j * (E * (z * k)) : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ) = (z * j * mn : ℝ) / D.q := by
      rw [hEQr, hmnk]; push_cast; ring
    have e2 : (z * j * m : ℝ) / D.q = (z * j * mn : ℝ) / D.q + (((z * j * t : ℤ)) : ℝ) := by
      rw [htr]; push_cast; field_simp
    have e3 : (((z : ℤ) * j * u : ℤ) : ℝ) / ((D.h * D.q : ℕ) : ℝ) =
        (z * j * m : ℝ) / D.q + (z * j : ℝ) / ((D.h * D.q : ℕ) : ℝ) := by
      push_cast; rw [hmR]; field_simp; ring
    have e4 : dist1 ((z * j * mn : ℝ) / D.q) = dist1 ((z * j * m : ℝ) / D.q) := by
      rw [e2, dist1_add_int]
    have h2 := dist1_le_add ((z * j * m : ℝ) / D.q) ((z * j : ℝ) / ((D.h * D.q : ℕ) : ℝ))
    rw [← e3] at h2
    have hsmall : (z * j : ℝ) / ((D.h * D.q : ℕ) : ℝ) ≤ 1 / (D.M : ℝ) := by
      have hDr : (0 : ℝ) < ((D.h * D.q : ℕ) : ℝ) := by
        have := D.h_ge
        exact_mod_cast Nat.mul_pos (by omega) hq0
      rw [div_le_div_iff₀ hDr hMr]
      have h1 : (z : ℝ) ≤ 2 * D.C := by exact_mod_cast hz2
      have h2' : (j : ℝ) ≤ D.q := by exact_mod_cast hj.le
      have h3 : (2 * D.C * D.M : ℝ) ≤ D.h := by exact_mod_cast D.h_ge.le
      push_cast
      have h4 : (z : ℝ) * j ≤ 2 * D.C * D.q := by
        calc (z : ℝ) * j ≤ (2 * D.C) * D.q := mul_le_mul h1 h2' (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_left h3 hqr.le]
    have h5 : |(z * j : ℝ) / ((D.h * D.q : ℕ) : ℝ)| ≤ 1 / (D.M : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; exact hsmall
    rw [e1, e4]
    have : (2 : ℝ) / D.M = 1 / D.M + 1 / D.M := by ring
    rw [this]
    linarith

/-- The conditions on a triple `(x, u)` with pattern `S`. -/
def G (S : Finset ℕ) (x u : ℤ) : Prop :=
  (∀ p ∈ D.Pq, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) ∧ ¬ x ≡ D.r [ZMOD D.q] ∧
    u ≡ 1 [ZMOD D.h] ∧ u * D.r ≡ x [ZMOD D.q] ∧ D.Sx x = S

open Classical in
/-- The bad times for pattern `S` and layer `z`. -/
noncomputable def Bad2 (S : Finset ℕ) (z : ℕ) : Finset ℕ :=
  (range D.q).filter (fun j => ∃ x u : ℤ, D.G S x u ∧
    dist1 (((z : ℤ) * j * u : ℤ) / ((D.h * D.q : ℕ) : ℝ)) < 1 / (D.M : ℝ))

lemma Sx_nonempty (x : ℤ) (hxr : ¬ x ≡ D.r [ZMOD D.q]) : (D.Sx x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply hxr
  have hpd : ∀ p ∈ D.Pq, (p : ℤ) ∣ D.r - x := by
    intro p hp
    by_contra hn
    have : p ∈ D.Sx x := Finset.mem_filter.2 ⟨hp, fun h => hn (Int.modEq_iff_dvd.1 h)⟩
    rw [hne] at this; simp at this
  have : D.q ∣ (D.r - x).natAbs := by
    unfold OffData.q
    exact Finset.prod_primes_dvd (D.r - x).natAbs (fun p hp => (D.hPp p hp).prime)
      (fun p hp => Int.natCast_dvd.1 (hpd p hp))
  exact Int.modEq_iff_dvd.2 (Int.natCast_dvd.2 this)

/-- Bound for the bad set of a pattern with at least two primes. -/
lemma card_Bad2 (S : Finset ℕ) (hS : S ⊆ D.Pq) (h2 : 2 ≤ S.card) (z : ℕ) (hz1 : 1 ≤ z)
    (hz2 : z ≤ 2 * D.C) :
    ((D.Bad2 S z).card : ℝ) ≤ D.q * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2)) := by
  classical
  have hMr : (0 : ℝ) < D.M := by have := D.hM; have := D.hC; exact_mod_cast (by omega : 0 < D.M)
  have hCr : (8 : ℝ) ≤ D.C := by exact_mod_cast D.hC
  have hqr : (0 : ℝ) < D.q := by exact_mod_cast D.q_pos
  by_cases hne : (D.Bad2 S z).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨j0, hj0⟩ := hne
  have hj0' := (Finset.mem_filter.1 hj0).2
  obtain ⟨x0, u0, hG0, hd0⟩ := hj0'
  obtain ⟨hx0, hxr0, hu10, hu20, hS0⟩ := hG0
  obtain ⟨E, Q, n', hE, hQ, hq, hQdef, hEdef, hcop, himp⟩ := D.reduce x0 u0 z hx0 hz1 hz2 hu10 hu20
  have hsub : D.Bad2 S z ⊆ (range (E * Q)).filter
      (fun j : ℕ => dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < 2 / (D.M : ℝ)) := by
    intro j hj
    have hj' := Finset.mem_filter.1 hj
    rw [Finset.mem_filter]
    obtain ⟨hjr, x, u, hG, hd⟩ := hj'
    refine ⟨by rw [← hq]; exact hjr, ?_⟩
    have hjq : j < D.q := Finset.mem_range.1 hjr
    obtain ⟨hx, hxr, hu1, hu2, hS1⟩ := hG
    have hS' : ∀ p ∈ D.Pq, (x ≡ D.r [ZMOD p] ↔ x0 ≡ D.r [ZMOD p]) := by
      intro p hp
      have h1 : p ∈ D.Sx x ↔ p ∈ D.Sx x0 := by rw [hS1, hS0]
      simp only [OffData.Sx, Finset.mem_filter] at h1
      constructor
      · intro h; by_contra hn; exact (h1.2 ⟨hp, hn⟩).2 h
      · intro h; by_contra hn; exact (h1.1 ⟨hp, hn⟩).2 h
    obtain ⟨w, hw⟩ := D.uniq_u x x0 u u0 hx hx0 hS' hu1 hu10 hu2 hu20
    have hDr : (0 : ℝ) < ((D.h * D.q : ℕ) : ℝ) := by
      have := D.h_ge
      exact_mod_cast Nat.mul_pos (by omega) D.q_pos
    have hu : u = u0 + ((D.h * D.q : ℕ) : ℤ) * w := by linarith
    have hh0 : (D.h : ℝ) ≠ 0 := by have := D.h_ge; exact_mod_cast (by omega : D.h ≠ 0)
    have hq0' : (D.q : ℝ) ≠ 0 := hqr.ne'
    have e : (((z : ℤ) * j * u : ℤ) : ℝ) / ((D.h * D.q : ℕ) : ℝ) =
        (((z : ℤ) * j * u0 : ℤ) : ℝ) / ((D.h * D.q : ℕ) : ℝ) + (((z * j * w : ℤ)) : ℝ) := by
      rw [hu]; push_cast; field_simp
    rw [e, dist1_add_int] at hd
    exact himp j hjq hd
  have hcard := Finset.card_le_card hsub
  have hcu := count_units E Q n' hE hQ hcop (2 / (D.M : ℝ)) (by positivity)
  have hcardR : ((D.Bad2 S z).card : ℝ) ≤
      (((range (E * Q)).filter
        (fun j : ℕ => dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < 2 / (D.M : ℝ))).card : ℝ) := by
    exact_mod_cast hcard
  -- size of Q
  have hQge : (2 * D.C + 1) ^ 2 ≤ Q := by
    rw [hQdef, hS0]
    have h1 : (2 * D.C + 1) ^ S.card ≤ ∏ p ∈ S, p := Finset.pow_card_le_prod _ _ _ (fun p hp => by
      have := D.hP2C p (hS hp); omega)
    have h3 : (2 * D.C + 1) ^ 2 ≤ (2 * D.C + 1) ^ S.card :=
      Nat.pow_le_pow_right (by omega) h2
    exact h3.trans h1
  have hQr : (4 : ℝ) * (D.C : ℝ) ^ 2 ≤ Q := by
    have : ((2 * D.C + 1) ^ 2 : ℕ) ≤ Q := hQge
    have h4 : (4 : ℝ) * (D.C : ℝ) ^ 2 ≤ ((2 * D.C + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have h5 : (((2 * D.C + 1) ^ 2 : ℕ) : ℝ) ≤ Q := by exact_mod_cast this
    push_cast at h5 h4 ⊢
    nlinarith
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  have hQr0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hEQ : ((E * Q : ℕ) : ℝ) = D.q := by rw [← hq]
  have hE4 : (E : ℝ) ≤ D.q * (1 / (4 * (D.C : ℝ) ^ 2)) := by
    have hC2 : (0 : ℝ) < 4 * (D.C : ℝ) ^ 2 := by positivity
    rw [mul_one_div, le_div_iff₀ hC2]
    have : (E : ℝ) * (4 * (D.C : ℝ) ^ 2) ≤ E * Q := mul_le_mul_of_nonneg_left hQr hEr.le
    rw [← hEQ]; push_cast; linarith
  have : (E : ℝ) * (2 * (2 / (D.M : ℝ)) * Q + 1) = (E * Q : ℝ) * (4 / D.M) + E := by
    field_simp; ring
  have hEQ' : ((E : ℝ) * Q) = D.q := by rw [← hEQ]; push_cast; ring
  rw [this, hEQ'] at hcu
  calc ((D.Bad2 S z).card : ℝ) ≤ _ := hcardR
    _ ≤ _ := hcu
    _ ≤ _ := by nlinarith [hE4]

lemma card_S2 : (D.Pq.powerset.filter (fun S : Finset ℕ => 2 ≤ S.card)).card ≤ 4 := by
  classical
  have hsub : D.Pq.powerset.filter (fun S : Finset ℕ => 2 ≤ S.card) ⊆
      Finset.powersetCard 2 D.Pq ∪ Finset.powersetCard 3 D.Pq := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hsub, hc⟩ := hS
    have h3 := Finset.card_le_card hsub
    have h4 := D.hcard3
    rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
    by_cases h : S.card = 2
    · exact Or.inl ⟨hsub, h⟩
    · exact Or.inr ⟨hsub, by omega⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_powersetCard, Finset.card_powersetCard]
  have h4 := D.hcard3
  have : D.Pq.card = 0 ∨ D.Pq.card = 1 ∨ D.Pq.card = 2 ∨ D.Pq.card = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

/-- Multiples of a prime `p ∣ q` in `[0, q)`. -/
lemma card_dvd (p : ℕ) (hp : p ∈ D.Pq) :
    (((range D.q).filter (fun j : ℕ => p ∣ j)).card : ℝ) ≤ D.q / (2 * D.C) := by
  obtain ⟨e, he⟩ := D.p_dvd_q p hp
  have hp0 := (D.hPp p hp).pos
  have : (range D.q).filter (fun j : ℕ => p ∣ j) = (range (e * p)).filter (fun j : ℕ => p ∣ j) := by
    rw [he, mul_comm]
  rw [this, card_multiples e p hp0]
  have hpr : (2 * (D.C : ℝ) + 1) ≤ p := by exact_mod_cast D.hP2C p hp
  have hqe : (D.q : ℝ) = p * e := by exact_mod_cast he
  have hCr : (8 : ℝ) ≤ D.C := by exact_mod_cast D.hC
  rw [le_div_iff₀ (by positivity)]
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  nlinarith

/-- **Lemma offset (admissible offsets exist).**  For a product `q` of one to three distinct primes
in `(2C, M/2]` coprime to `h` and a residue `r` with `r ≡ 1, 2` modulo each of these primes there is
`j ∈ [1, q)` such that, for every `x` with residues `1, 2` modulo each prime and `x ≢ r (mod q)`,
every layer `1 ≤ z ≤ 2C` and every `u ≡ 1 (mod h)` with `u r ≡ x (mod q)`, the point
`z j u/(h q)` is at distance `≥ 1/M` from the integers. -/
theorem offset_exists : ∃ j : ℕ, 1 ≤ j ∧ j < D.q ∧
    ∀ x : ℤ, (∀ p ∈ D.Pq, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) → ¬ x ≡ D.r [ZMOD D.q] →
      ∀ z : ℕ, 1 ≤ z → z ≤ 2 * D.C → ∀ u : ℤ, u ≡ 1 [ZMOD D.h] → u * D.r ≡ x [ZMOD D.q] →
        1 / (D.M : ℝ) ≤ dist1 (((z : ℤ) * j * u : ℤ) / ((D.h * D.q : ℕ) : ℝ)) := by
  classical
  have hMr : (0 : ℝ) < D.M := by have := D.hM; have := D.hC; exact_mod_cast (by omega : 0 < D.M)
  have hCr : (8 : ℝ) ≤ D.C := by exact_mod_cast D.hC
  have hMC : (128 : ℝ) * D.C ≤ D.M := by exact_mod_cast D.hM
  have hqr : (0 : ℝ) < D.q := by exact_mod_cast D.q_pos
  set A : Finset ℕ := (range D.q).filter (fun j => ∃ p ∈ D.Pq, p ∣ j) with hA
  set S2 := D.Pq.powerset.filter (fun S : Finset ℕ => 2 ≤ S.card) with hS2
  set Bad : Finset ℕ := A ∪ S2.biUnion (fun S => (Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z)) with hBad
  have hAle : (A.card : ℝ) ≤ 3 * (D.q / (2 * D.C)) := by
    have hsub : A ⊆ D.Pq.biUnion (fun p => (range D.q).filter (fun j : ℕ => p ∣ j)) := by
      intro j hj
      rw [hA, Finset.mem_filter] at hj
      obtain ⟨hjr, p, hp, hpj⟩ := hj
      exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hjr, hpj⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((∑ p ∈ D.Pq, ((range D.q).filter (fun j : ℕ => p ∣ j)).card : ℕ) : ℝ) ≤
        ∑ p ∈ D.Pq, (D.q / (2 * D.C) : ℝ) := by
      push_cast
      exact Finset.sum_le_sum (fun p hp => D.card_dvd p hp)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (D.Pq.card : ℝ) ≤ 3 := by exact_mod_cast D.hcard3
    have h4 : (A.card : ℝ) ≤ ((∑ p ∈ D.Pq, ((range D.q).filter (fun j : ℕ => p ∣ j)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h5 : (0 : ℝ) ≤ D.q / (2 * D.C) := by positivity
    nlinarith
  have hBle : ((S2.biUnion (fun S => (Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z))).card : ℝ) ≤
      4 * (2 * D.C) * (D.q * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2))) := by
    have h1 : (S2.biUnion (fun S => (Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z))).card ≤
        ∑ S ∈ S2, ((Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z)).card := Finset.card_biUnion_le
    have h2 : ∀ S ∈ S2, (((Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z)).card : ℝ) ≤
        (2 * D.C) * (D.q * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2))) := by
      intro S hS
      rw [hS2, Finset.mem_filter, Finset.mem_powerset] at hS
      have h3 := Finset.card_biUnion_le (s := Icc 1 (2 * D.C)) (t := fun z => D.Bad2 S z)
      have h4 : ((∑ z ∈ Icc 1 (2 * D.C), (D.Bad2 S z).card : ℕ) : ℝ) ≤
          ∑ z ∈ Icc 1 (2 * D.C), (D.q * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2))) := by
        push_cast
        refine Finset.sum_le_sum (fun z hz => ?_)
        rw [Finset.mem_Icc] at hz
        exact D.card_Bad2 S hS.1 hS.2 z hz.1 hz.2
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h4
      have h5 : ((((Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z)).card : ℕ) : ℝ) ≤
          ((∑ z ∈ Icc 1 (2 * D.C), (D.Bad2 S z).card : ℕ) : ℝ) := by exact_mod_cast h3
      have : ((2 * D.C + 1 - 1 : ℕ) : ℝ) = 2 * D.C := by
        rw [Nat.add_sub_cancel]; push_cast; ring
      rw [this] at h4
      exact h5.trans h4
    have h3 : ((∑ S ∈ S2, ((Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z)).card : ℕ) : ℝ) ≤
        ∑ S ∈ S2, ((2 * D.C) * (D.q * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2))) : ℝ) := by
      push_cast
      exact Finset.sum_le_sum h2
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : (S2.card : ℝ) ≤ 4 := by exact_mod_cast D.card_S2
    have h6 : (0 : ℝ) ≤ (2 * D.C) * (D.q * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2))) := by positivity
    have h5 : (((S2.biUnion (fun S => (Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z))).card : ℕ) : ℝ) ≤
        ((∑ S ∈ S2, ((Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    nlinarith
  have hBadlt : (Bad.card : ℝ) < D.q := by
    have h1 : Bad.card ≤ A.card + (S2.biUnion (fun S => (Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z))).card :=
      Finset.card_union_le _ _
    have h2 : (Bad.card : ℝ) ≤ A.card + ((S2.biUnion (fun S => (Icc 1 (2 * D.C)).biUnion (fun z => D.Bad2 S z))).card : ℝ) := by
      exact_mod_cast h1
    have h3 := offset_arith (D.C : ℝ) (D.M : ℝ) hCr hMC
    have e1 : (D.q : ℝ) * (3 / (2 * D.C) + 8 * D.C * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2))) <
        D.q * (3 / 4) := mul_lt_mul_of_pos_left h3 hqr
    have e2 : (D.q : ℝ) * (3 / (2 * D.C) + 8 * D.C * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2))) =
        3 * (D.q / (2 * D.C)) + 4 * (2 * D.C) * (D.q * (4 / D.M + 1 / (4 * (D.C : ℝ) ^ 2))) := by
      field_simp; ring
    nlinarith
  have hBsub : Bad ⊆ range D.q := by
    intro j hj
    rw [hBad, Finset.mem_union] at hj
    rcases hj with hj | hj
    · exact (Finset.mem_filter.1 hj).1
    · obtain ⟨S, _, hj⟩ := Finset.mem_biUnion.1 hj
      obtain ⟨z, _, hj⟩ := Finset.mem_biUnion.1 hj
      exact (Finset.mem_filter.1 hj).1
  have hex : ∃ j ∈ range D.q, j ∉ Bad := by
    by_contra hne
    push Not at hne
    have : range D.q ⊆ Bad := hne
    have := Finset.card_le_card this
    simp at this
    have h2 : (D.q : ℝ) ≤ Bad.card := by exact_mod_cast this
    linarith
  obtain ⟨j, hjr, hjB⟩ := hex
  have hjq : j < D.q := Finset.mem_range.1 hjr
  have hj0 : j ≠ 0 := by
    intro h0
    apply hjB
    rw [hBad, Finset.mem_union]
    left
    rw [hA, Finset.mem_filter]
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one D.hcard1)
    exact ⟨by rw [h0]; exact Finset.mem_range.2 D.q_pos, p, hp, by rw [h0]; exact dvd_zero _⟩
  refine ⟨j, by omega, hjq, ?_⟩
  intro x hx hxr z hz1 hz2 u hu1 hu2
  by_contra hlt
  push Not at hlt
  have hSne := D.Sx_nonempty x hxr
  have hSsub : D.Sx x ⊆ D.Pq := Finset.filter_subset _ _
  have hcard1 : 1 ≤ (D.Sx x).card := Finset.card_pos.2 hSne
  by_cases hc : (D.Sx x).card = 1
  · -- a single prime: the bad time is a multiple of it
    obtain ⟨p0, hp0⟩ := Finset.card_eq_one.1 hc
    obtain ⟨E, Q, n', hE, hQ, hq, hQdef, hEdef, hcop, himp⟩ := D.reduce x u z hx hz1 hz2 hu1 hu2
    have hQp : Q = p0 := by rw [hQdef, hp0]; simp
    have hp0P : p0 ∈ D.Pq := hSsub (by rw [hp0]; exact Finset.mem_singleton_self _)
    have hθ : (2 : ℝ) / D.M ≤ 1 / (Q : ℝ) := by
      rw [hQp, div_le_div_iff₀ hMr (by exact_mod_cast (D.hPp p0 hp0P).pos)]
      have := D.hPM p0 hp0P
      have : (2 * p0 : ℝ) ≤ D.M := by exact_mod_cast this
      linarith
    have hdist := himp j hjq hlt
    have hsubset := count_single E Q n' hQ hcop (2 / (D.M : ℝ)) hθ
    have hjmem : j ∈ (range (E * Q)).filter
        (fun j : ℕ => dist1 (((j * (E * n') : ℕ) : ℝ) / ((E * Q : ℕ) : ℝ)) < 2 / (D.M : ℝ)) :=
      Finset.mem_filter.2 ⟨by rw [← hq]; exact hjr, hdist⟩
    have := (Finset.mem_filter.1 (hsubset hjmem)).2
    rw [hQp] at this
    apply hjB
    rw [hBad, Finset.mem_union]
    left
    rw [hA, Finset.mem_filter]
    exact ⟨hjr, p0, hp0P, this⟩
  · have h2 : 2 ≤ (D.Sx x).card := by omega
    apply hjB
    rw [hBad, Finset.mem_union]
    right
    rw [Finset.mem_biUnion]
    refine ⟨D.Sx x, ?_, ?_⟩
    · rw [hS2, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hSsub, h2⟩
    · rw [Finset.mem_biUnion]
      refine ⟨z, Finset.mem_Icc.2 ⟨hz1, hz2⟩, ?_⟩
      unfold OffData.Bad2
      rw [Finset.mem_filter]
      exact ⟨hjr, x, u, ⟨hx, hxr, hu1, hu2, rfl⟩, hlt⟩

end OffData


/-! ### From a 3-CNF formula to a system with offsets -/

section CNFAssembly

variable {ν : ℕ}

/-- The offset property of a clause: `j ∈ [1, q)` and the admissibility inequality for every
solution pattern. -/
def ClauseOff (D : CNFData ν) (C M h : ℕ) (Cl : Clause ν) (j : ℕ) : Prop :=
  1 ≤ j ∧ j < D.qC Cl ∧
    ∀ x : ℤ, (∀ i, x ≡ 1 [ZMOD D.π i] ∨ x ≡ 2 [ZMOD D.π i]) →
      ¬ x ≡ (D.rC Cl : ℤ) [ZMOD D.qC Cl] →
      ∀ z : ℕ, 1 ≤ z → z ≤ 2 * C → ∀ u : ℤ, u ≡ 1 [ZMOD h] → u * (D.rC Cl : ℤ) ≡ x [ZMOD D.qC Cl] →
        1 / (M : ℝ) ≤ dist1 (((z : ℤ) * j * u : ℤ) / ((h * D.qC Cl : ℕ) : ℝ))

/-- Hypotheses on the parameters used to pass from a formula to a system. -/
structure CNFParams (D : CNFData ν) where
  C : ℕ
  M : ℕ
  h : ℕ
  hC : 8 ≤ C
  hM : 128 * C ≤ M
  hh : h.Prime
  hhb : 4 * C * (2 * C + 1) * M ≤ h
  hπ : ∀ i, 2 * C < D.π i ∧ 2 * D.π i ≤ M
  hπM : ∀ i, ¬ D.π i ∣ M
  h3M : ¬ 3 ∣ M
  hcl : ∀ Cl ∈ D.Φ, Cl.card ≤ 3

/-- The exclusions of the system built from the formula: the unary ones (offset `1`) and one
offset exclusion per clause. -/
noncomputable def Yset (D : CNFData ν) (J : Clause ν → ℕ) : Finset (ℤ × ℕ × ℕ) :=
  (Finset.univ.biUnion fun i : Fin ν => (Finset.Icc 3 (D.π i - 1)).image
      (fun r : ℕ => ((r : ℤ), D.π i, 1))) ∪
    D.Φ.image (fun Cl => ((D.rC Cl : ℤ), D.qC Cl, J Cl))

namespace CNFParams
variable {D : CNFData ν} (A : CNFParams D)

lemma h_gt : 2 * A.C * A.M < A.h := by
  have := A.hhb; have := A.hC; have := A.hM
  have h2 : 0 < A.C * A.M := Nat.mul_pos (by omega) (by omega)
  have h3 : 0 ≤ A.C * A.C * A.M := Nat.zero_le _
  nlinarith

lemma two_C_le_h : 2 * A.C ≤ A.h := by
  have := A.h_gt
  have := A.hM
  have := A.hC
  have h1 : 2 * A.C ≤ 2 * A.C * A.M := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- For each clause an offset exists (the counting lemma). -/
theorem exists_off (Cl : Clause ν) (hCl : Cl ∈ D.Φ) : ∃ j, ClauseOff D A.C A.M A.h Cl j := by
  classical
  have hne := D.hne Cl hCl
  have hinj : Set.InjOn (fun l : Fin ν × Bool => D.π l.1) (Cl : Set (Fin ν × Bool)) := by
    intro l hl l' hl' he
    exact D.hdist Cl hCl l hl l' hl' (D.hinj he)
  have hqq : ∏ p ∈ Cl.image (fun l => D.π l.1), p = D.qC Cl := by
    unfold CNFData.qC
    exact Finset.prod_image hinj
  let od : OffData :=
    { C := A.C, M := A.M, h := A.h, Pq := Cl.image (fun l => D.π l.1), r := (D.rC Cl : ℤ)
      hC := A.hC, hM := A.hM, hh := A.hhb
      hPp := fun p hp => by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        exact D.hprime _
      hP2C := fun p hp => by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        exact (A.hπ _).1
      hPM := fun p hp => by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        exact (A.hπ _).2
      hcard1 := by
        obtain ⟨l, hl⟩ := hne
        exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hl⟩
      hcard3 := (Finset.card_image_le).trans (A.hcl Cl hCl)
      hcop := by
        apply Nat.Coprime.prod_right
        intro p hp
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        have h1 := (A.hπ l.1).2
        have h2 := A.h_gt
        have h3 := A.hC
        have h4 := A.hM
        exact (Nat.coprime_primes A.hh (D.hprime _)).2 (by
          have : 0 < A.C * A.M := Nat.mul_pos (by omega) (by omega)
          nlinarith)
      hr := fun p hp => by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        have h1 : (D.rC Cl : ℤ) ≡ (CNFData.eC Cl l.1 : ℕ) [ZMOD D.π l.1] :=
          Int.natCast_modEq_iff.2 (D.rC_spec Cl l.1)
        unfold CNFData.eC at h1
        split_ifs at h1
        · right; simpa using h1
        · left; simpa using h1 }
  obtain ⟨j, hj1, hjq, hj⟩ := od.offset_exists
  have hq : od.q = D.qC Cl := hqq
  refine ⟨j, hj1, by rw [← hq]; exact hjq, ?_⟩
  intro x hx hxr z hz1 hz2 u hu1 hu2
  have := hj x (fun p hp => by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
    exact hx l.1) (by rw [hq]; exact hxr) z hz1 hz2 u hu1 (by rw [hq]; exact hu2)
  rw [hq] at this
  exact this

lemma Y_spec (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl)) :
    ∀ y ∈ Yset D J, (∃ Q ⊆ D.Z, y.2.1 = ∏ p ∈ Q, p) ∧ 2 ≤ y.2.1 ∧ IsCoprime y.1 (y.2.1 : ℤ) ∧
      1 ≤ y.2.2 ∧ 2 * A.C * A.M * y.2.2 < A.h * y.2.1 := by
  classical
  intro y hy
  have hgt := A.h_gt
  rcases Finset.mem_union.1 hy with hy | hy
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at hr
    have hp3 := D.hge3 i
    refine ⟨⟨{D.π i}, ?_, by simp⟩, by simp; omega, ?_, by simp, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    · simp only
      apply Nat.isCoprime_iff_coprime.2
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd (D.hprime i)]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · simp only
      nlinarith
  · obtain ⟨Cl, hCl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hj1, hjq, _⟩ := hJ Cl hCl
    have h3 := D.qC_ge Cl hCl
    have hinj : Set.InjOn (fun l : Fin ν × Bool => D.π l.1) (Cl : Set (Fin ν × Bool)) := by
      intro l hl l' hl' he
      exact D.hdist Cl hCl l hl l' hl' (D.hinj he)
    refine ⟨⟨Cl.image (fun l => D.π l.1), ?_, ?_⟩, by simp only; omega,
      Nat.isCoprime_iff_coprime.2 (D.rC_coprime Cl hCl), hj1, ?_⟩
    · intro p hp
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_image.2 ⟨l.1, Finset.mem_univ _, rfl⟩
    · simp only
      unfold CNFData.qC
      rw [Finset.prod_image hinj]
    · simp only
      have : A.h * (J Cl) < A.h * D.qC Cl := Nat.mul_lt_mul_of_pos_left hjq (by omega)
      have h4 : 2 * A.C * A.M * J Cl ≤ A.h * J Cl := Nat.mul_le_mul_right _ hgt.le
      omega

/-- The system with offsets built from a formula. -/
noncomputable def toG (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl)) :
    GSys where
  C := A.C
  M := A.M
  h := A.h
  g := 3
  k := Bp A.C
  N := 2 * A.C * A.M
  B := Bp A.C
  P := D.Z
  Z := D.Z
  Y := Yset D J
  hC := by have := A.hC; omega
  hM := by have := A.hC; have := A.hM; omega
  hh := A.hh
  hhb := A.hhb
  hPp := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact D.hprime i
  hP2C := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact (A.hπ i).1
  hPM := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    have := (A.hπ i).2; omega
  hPd := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact A.hπM i
  hZP := subset_rfl
  hY := A.Y_spec J hJ
  hg := by norm_num
  hgM := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 A.h3M
  hN := le_rfl
  hchain := fun _ => by
    have h1 := A.hM
    have h2 := A.hC
    have h3 : (2 * A.C - 1) ^ 2 ≤ (2 * A.C) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : A.C * (128 * A.C) ≤ A.C * A.M := Nat.mul_le_mul_left _ h1
    nlinarith
  hBd := fun b h1 h2 => Bp_dvd _ b h1 h2
  hBc := Bp_coprime_hP A.C A.h A.hh A.two_C_le_h D.Z (fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨D.hprime i, (A.hπ i).1⟩)
  hNB := Nat.mul_le_mul_left _ (Nat.lt_pow_self (by norm_num)).le

lemma mem_X (J : Clause ν → ℕ) (rq : ℤ × ℕ) :
    rq ∈ D.X ↔ ∃ y ∈ Yset D J, (y.1, y.2.1) = rq := by
  classical
  unfold CNFData.X LonelyNPGap2.Yset
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
      exact ⟨((r : ℤ), D.π i, 1), Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨r, hr, rfl⟩⟩), rfl⟩
    · obtain ⟨Cl, hCl, rfl⟩ := Finset.mem_image.1 h
      exact ⟨((D.rC Cl : ℤ), D.qC Cl, J Cl), Finset.mem_union_right _
        (Finset.mem_image.2 ⟨Cl, hCl, rfl⟩), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨r, hr, rfl⟩⟩)
    · obtain ⟨Cl, hCl, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨Cl, hCl, rfl⟩)

lemma toG_solves (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl))
    (x : ℤ) : (A.toG J hJ).Solves x ↔ D.SolvesZX x := by
  unfold GSys.Solves CNFData.SolvesZX
  show (∀ p ∈ D.Z, ¬ (p : ℤ) ∣ x) ∧ (∀ y ∈ Yset D J, ¬ x ≡ y.1 [ZMOD y.2.1]) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun rq hrq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (mem_X (D := D) J rq).1 hrq
    exact h2 y hy
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    exact h2 (y.1, y.2.1) ((mem_X (D := D) J _).2 ⟨y, hy, rfl⟩)

lemma toG_adm (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl))
    (x : ℤ) (hx : D.SolvesZX x) : (A.toG J hJ).Adm x := by
  classical
  intro y hy
  have hxs : (A.toG J hJ).Solves x := (A.toG_solves J hJ x).2 hx
  rcases Finset.mem_union.1 hy with hy' | hy'
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hy'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
    refine (A.toG J hJ).adm_at_plain _ hy ⟨rfl, ?_⟩ x hxs
    have := (A.hπ i).2
    have := D.hge3 i
    show D.π i + 1 ≤ A.M
    omega
  · obtain ⟨Cl, hCl, rfl⟩ := Finset.mem_image.1 hy'
    obtain ⟨_, _, hspec⟩ := hJ Cl hCl
    intro z hz1 hz2 u hu1 hu2
    have hxr : ¬ x ≡ (D.rC Cl : ℤ) [ZMOD D.qC Cl] := by
      apply hx.2 ((D.rC Cl : ℤ), D.qC Cl)
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨Cl, hCl, rfl⟩)
    exact hspec x (fun i => D.res12 x hx i) hxr z hz1 hz2 u hu1 hu2

/-- **The gap reduction from 3-CNF.**  From a formula (with the parameters of `CNFParams`) one
gets a speed set `V` such that a satisfiable formula gives `ML(V) = 1/M` and an unsatisfiable one
gives `ML(V) < 1/(C M)`. -/
theorem cnf_gap : ∃ V : Finset ℕ,
    (Sat D.Φ → GSys.YesInst V A.M) ∧ (¬ Sat D.Φ → GSys.NoInst V A.M A.C) := by
  classical
  have hex : ∀ Cl : Clause ν, ∃ j : ℕ, Cl ∈ D.Φ → ClauseOff D A.C A.M A.h Cl j := by
    intro Cl
    by_cases hCl : Cl ∈ D.Φ
    · obtain ⟨j, hj⟩ := A.exists_off Cl hCl
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hCl⟩
  choose J hJ using hex
  refine ⟨(A.toG J hJ).V, fun hsat => ?_, fun hns => ?_⟩
  · obtain ⟨x, hx⟩ := D.sat_iff_solves.1 hsat
    exact (A.toG J hJ).promise_offset.1 ⟨x, (A.toG_solves J hJ x).2 hx, A.toG_adm J hJ x hx⟩
  · apply (A.toG J hJ).promise_offset.2
    rintro ⟨x, hx⟩
    exact hns (D.sat_iff_solves.2 ⟨x, (A.toG_solves J hJ x).1 hx⟩)

end CNFParams

end CNFAssembly

end LonelyNPGap2

open LonelyNPGap2 in
#print axioms count_units
open LonelyNPGap2 in
#print axioms OffData.card_Bad2
open LonelyNPGap2 in
#print axioms OffData.offset_exists
open LonelyNPGap2 in
#print axioms CNFParams.toG_solves
open LonelyNPGap2 in
#print axioms CNFParams.toG_adm
open LonelyNPGap2 in
#print axioms CNFParams.cnf_gap
