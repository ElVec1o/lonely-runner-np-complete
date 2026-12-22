/-
# Size bounds for the exponent-1/3 gap construction (Stage Z1)

Imports Mathlib, `LonelyNPGap`, `LonelyNPGap2` only.

What this file does, in plain terms.  The speed set `V` of a `GSys` (`LonelyNPGap`) is the union of
four families: the clock `{g^i j L}`, the reference speeds, the speeds of `Z`, and, for every
exclusion `y ∈ Y`, `2C` layer speeds.  We prove

* `GSys.card_V_le` : `|V| ≤ (k+1) N + (h-1)/2 + |Z| + 2 C |Y|`  (the sum of the family sizes);
* `GSys.speed_le`  : every speed is at most `g^k N h Pr + h M B Pr` (so its bit length is at most
  `k size g + size N + size h + size Pr + ...`, `GSys.size_speed_le`).

The system `CNFParams.toG` of `LonelyNPGap2` uses the clock depth `k = B'` (with
`B' = lcm(1..2C-1)`), which only serves the hypothesis `2 C M B' ≤ N g^k`; the least depth with
this property is `k = ⌈log_3 B'⌉`, which is the one of the size count of the paper.  We therefore
build `CNFParams.toGk`, the same system with `k := Nat.clog 3 (Bp C)`, and re-prove the gap
statement for it (`CNFParams.cnf_gapk`).  Nothing in the existing modules is changed.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.LonelyNPGap2

open Finset LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPGap LonelyNPGap2

namespace LonelyCxGap

/-! ## 1. Cardinality and size of the speeds of an arbitrary `GSys` -/

section Generic
variable (S : GSys)

lemma card_Vclock_le : S.Vclock.card ≤ (S.k + 1) * S.N := by
  unfold GSys.Vclock
  refine Finset.card_image_le.trans ?_
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  simp

lemma card_Vref_le : S.Vref.card ≤ (S.h - 1) / 2 := by
  unfold GSys.Vref
  refine Finset.card_image_le.trans ?_
  refine (Finset.card_filter_le _ _).trans ?_
  simp

lemma card_VZ_le : S.VZ.card ≤ S.Z.card := Finset.card_image_le

lemma card_VY_le : S.VY.card ≤ 2 * S.C * S.Y.card := by
  unfold GSys.VY
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ y ∈ S.Y, ((Finset.Icc 1 (2 * S.C)).image _).card
      ≤ ∑ _y ∈ S.Y, 2 * S.C := Finset.sum_le_sum (fun y _ => by
        refine Finset.card_image_le.trans ?_
        simp)
    _ = S.Y.card * (2 * S.C) := by simp
    _ = 2 * S.C * S.Y.card := Nat.mul_comm _ _

/-- **Z1 (cardinality).**  `|V| ≤ (k+1) N + (h-1)/2 + |Z| + 2 C |Y|`: the sum of the sizes of the
clock, the reference family, the family of `Z`, and the `2C` layers of every exclusion. -/
theorem card_V_le :
    S.V.card ≤ (S.k + 1) * S.N + (S.h - 1) / 2 + S.Z.card + 2 * S.C * S.Y.card := by
  unfold GSys.V
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le (S.Vclock ∪ S.Vref) S.VZ
  have h2 := Finset.card_union_le S.Vclock S.Vref
  have := card_Vclock_le S
  have := card_Vref_le S
  have := card_VZ_le S
  have := card_VY_le S
  omega

lemma Pr_ge_of_mem (p : ℕ) (hp : p ∈ S.P) : p ∣ S.Pr := Finset.dvd_prod_of_mem _ hp

lemma q_dvd_Pr (y : ℤ × ℕ × ℕ) (hy : y ∈ S.Y) : y.2.1 ∣ S.Pr := by
  obtain ⟨⟨Q, hQ, hq⟩, _⟩ := S.hY y hy
  rw [hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hQ

/-- **Z1 (size of the speeds).**  Every speed is at most `g^k N L + h M B Pr` (`L = h Pr`). -/
theorem speed_le (v : ℕ) (hv : v ∈ S.V) :
    v ≤ S.g ^ S.k * S.N * S.L + S.h * S.M * S.B * S.Pr := by
  have hPr := S.Pr_pos
  rcases (S.mem_V_iff v).1 hv with ⟨i, hi, j, hj1, hj2, _, rfl⟩ | ⟨c, hc1, hc2, hc3, rfl⟩ |
      ⟨p, hp, rfl⟩ | ⟨y, hy, z, hz1, hz2, rfl⟩
  · have h1 : S.g ^ i ≤ S.g ^ S.k := Nat.pow_le_pow_right S.hg hi
    have : S.g ^ i * j * S.L ≤ S.g ^ S.k * S.N * S.L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 hj2)
    omega
  · have : c ≤ S.h := by omega
    have : c * S.M * S.B * S.Pr ≤ S.h * S.M * S.B * S.Pr :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
    omega
  · have : S.Pr / p ≤ S.Pr := Nat.div_le_self _ _
    have : S.M * S.B * S.h * (S.Pr / p) ≤ S.M * S.B * S.h * S.Pr := Nat.mul_le_mul_left _ this
    have e : S.M * S.B * S.h * S.Pr = S.h * S.M * S.B * S.Pr := by ring
    omega
  · have hq := S.q_pos y hy
    have hd := q_dvd_Pr S y hy
    obtain ⟨w, hw⟩ := hd
    have hcl : coff S.h y.1 y.2.1 y.2.2 z < S.h * y.2.1 :=
      coff_lt _ _ _ _ _ (Nat.mul_pos S.hpos hq)
    have hPw : S.Pr / y.2.1 = w := by
      rw [hw]; exact Nat.mul_div_cancel_left _ hq
    rw [hPw]
    have h1 : coff S.h y.1 y.2.1 y.2.2 z * w ≤ S.h * S.Pr := by
      calc coff S.h y.1 y.2.1 y.2.2 z * w ≤ (S.h * y.2.1) * w := Nat.mul_le_mul_right _ hcl.le
        _ = S.h * (y.2.1 * w) := by ring
        _ = S.h * S.Pr := by rw [← hw]
    have : coff S.h y.1 y.2.1 y.2.2 z * S.M * S.B * w ≤ S.M * S.B * (S.h * S.Pr) := by
      calc coff S.h y.1 y.2.1 y.2.2 z * S.M * S.B * w
          = (coff S.h y.1 y.2.1 y.2.2 z * w) * (S.M * S.B) := by ring
        _ ≤ (S.h * S.Pr) * (S.M * S.B) := Nat.mul_le_mul_right _ h1
        _ = S.M * S.B * (S.h * S.Pr) := by ring
    have e : S.M * S.B * (S.h * S.Pr) = S.h * S.M * S.B * S.Pr := by ring
    omega

lemma size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

lemma size_pow_le (g k : ℕ) : Nat.size (g ^ k) ≤ k * Nat.size g + 1 := by
  rw [Nat.size_le]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · calc g ^ k < (2 ^ Nat.size g) ^ k := Nat.pow_lt_pow_left (Nat.lt_size_self g) hk.ne'
      _ = 2 ^ (Nat.size g * k) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (k * Nat.size g + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm]; omega)

lemma size_add_le (a b T : ℕ) (ha : Nat.size a ≤ T) (hb : Nat.size b ≤ T) :
    Nat.size (a + b) ≤ T + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 : a < 2 ^ T := Nat.size_le.1 ha
  have h2 : b < 2 ^ T := Nat.size_le.1 hb
  omega

/-- **Z1 (bit length of the speeds).**  The bit length of a speed is at most
`k size g + size N + size h + size Pr + size M + size B + 2`. -/
theorem size_speed_le (v : ℕ) (hv : v ∈ S.V) :
    Nat.size v ≤ S.k * Nat.size S.g + Nat.size S.N + Nat.size S.h + Nat.size S.Pr +
      Nat.size S.M + Nat.size S.B + 2 := by
  have h1 := speed_le S v hv
  set T := S.k * Nat.size S.g + Nat.size S.N + Nat.size S.h + Nat.size S.Pr +
      Nat.size S.M + Nat.size S.B + 1 with hT
  have hA : Nat.size (S.g ^ S.k * S.N * S.L) ≤ T := by
    have e1 := size_mul_le (S.g ^ S.k * S.N) S.L
    have e2 := size_mul_le (S.g ^ S.k) S.N
    have e3 := size_pow_le S.g S.k
    have e4 := size_mul_le S.h S.Pr
    have e5 : S.L = S.h * S.Pr := rfl
    rw [e5] at e1 ⊢
    omega
  have hB : Nat.size (S.h * S.M * S.B * S.Pr) ≤ T := by
    have e1 := size_mul_le (S.h * S.M * S.B) S.Pr
    have e2 := size_mul_le (S.h * S.M) S.B
    have e3 := size_mul_le S.h S.M
    omega
  have := size_add_le _ _ T hA hB
  exact (Nat.size_le_size h1).trans this

end Generic

end LonelyCxGap

/-! ## 2. The system with the short clock depth `k = ⌈log_3 B'⌉` -/

namespace LonelyNPGap2
namespace CNFParams
section ToGk
variable {ν : ℕ} {D : CNFData ν} (A : CNFParams D)

/-- The system of `CNFParams.toG` with the clock depth `k := ⌈log_3 B'⌉` instead of `k := B'`.  The
only hypotheses on `k` are `1 ≤ k → (g+1)(2C-1)^2 ≤ N` (independent of `k`) and
`2 C M B' ≤ N g^k`, which holds since `B' ≤ 3^{⌈log_3 B'⌉}`. -/
noncomputable def toGk (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl)) :
    GSys :=
  { A.toG J hJ with
    k := Nat.clog 3 (Bp A.C)
    hchain := fun _ => (A.toG J hJ).hchain (A.toG J hJ).B_pos
    hNB := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by show 1 < 3; norm_num) _) }

lemma toGk_solves (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl))
    (x : ℤ) : (A.toGk J hJ).Solves x ↔ D.SolvesZX x := A.toG_solves J hJ x

lemma toGk_adm (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl))
    (x : ℤ) (hx : D.SolvesZX x) : (A.toGk J hJ).Adm x := A.toG_adm J hJ x hx

/-- **The gap reduction from 3-CNF with the short clock.**  Same statement as
`CNFParams.cnf_gap`, for the system `toGk` of clock depth `⌈log_3 B'⌉`. -/
theorem cnf_gapk : ∃ (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl)),
    (Sat D.Φ → GSys.YesInst (A.toGk J hJ).V A.M) ∧ (¬ Sat D.Φ → GSys.NoInst (A.toGk J hJ).V A.M A.C) := by
  classical
  have hex : ∀ Cl : Clause ν, ∃ j : ℕ, Cl ∈ D.Φ → ClauseOff D A.C A.M A.h Cl j := by
    intro Cl
    by_cases hCl : Cl ∈ D.Φ
    · obtain ⟨j, hj⟩ := A.exists_off Cl hCl
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hCl⟩
  choose J hJ using hex
  refine ⟨J, hJ, fun hsat => ?_, fun hns => ?_⟩
  · obtain ⟨x, hx⟩ := D.sat_iff_solves.1 hsat
    exact (A.toGk J hJ).promise_offset.1 ⟨x, (A.toGk_solves J hJ x).2 hx, A.toGk_adm J hJ x hx⟩
  · apply (A.toGk J hJ).promise_offset.2
    rintro ⟨x, hx⟩
    exact hns (D.sat_iff_solves.2 ⟨x, (A.toGk_solves J hJ x).1 hx⟩)

end ToGk
end CNFParams
end LonelyNPGap2

namespace LonelyNPGap2
namespace CNFParams
section Bounds
variable {ν : ℕ} {D : CNFData ν} (A : CNFParams D)

lemma card_Yset_le (J : Clause ν → ℕ) (Pm : ℕ) (hP : ∀ i, D.π i ≤ Pm) :
    (Yset D J).card ≤ ν * Pm + D.Φ.card := by
  classical
  unfold Yset
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.biUnion fun i : Fin ν => ((Finset.Icc 3 (D.π i - 1)).image
      (fun r : ℕ => ((r : ℤ), D.π i, 1)))).card ≤ ν * Pm := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i : Fin ν, ((Finset.Icc 3 (D.π i - 1)).image
          (fun r : ℕ => ((r : ℤ), D.π i, 1))).card ≤ ∑ _i : Fin ν, Pm :=
          Finset.sum_le_sum fun i _ => by
            refine Finset.card_image_le.trans ?_
            have := hP i
            simp only [Nat.card_Icc]
            omega
      _ = ν * Pm := by simp
  have h2 : (D.Φ.image (fun Cl => ((D.rC Cl : ℤ), D.qC Cl, J Cl))).card ≤ D.Φ.card :=
    Finset.card_image_le
  omega

lemma card_Z_le : D.Z.card ≤ ν := by
  unfold CNFData.Z
  exact Finset.card_image_le.trans (by simp)

/-- **Z1 (cardinality for the formula system).**  For any bound `Pm` of the variable primes,
`|V| ≤ (⌈log_3 B'⌉ + 1)(2 C M) + (h-1)/2 + ν + 2 C (ν Pm + m)`, `m` the number of clauses: the clock,
the reference family, `Z`, and the layers of the unary and clause exclusions. -/
theorem card_V_toGk_le (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl))
    (Pm : ℕ) (hP : ∀ i, D.π i ≤ Pm) :
    (A.toGk J hJ).V.card ≤ (Nat.clog 3 (Bp A.C) + 1) * (2 * A.C * A.M) + (A.h - 1) / 2 + ν +
      2 * A.C * (ν * Pm + D.Φ.card) := by
  have h := LonelyCxGap.card_V_le (A.toGk J hJ)
  have e1 : (A.toGk J hJ).k = Nat.clog 3 (Bp A.C) := rfl
  have e2 : (A.toGk J hJ).N = 2 * A.C * A.M := rfl
  have e3 : (A.toGk J hJ).h = A.h := rfl
  have e4 : (A.toGk J hJ).C = A.C := rfl
  have e5 : (A.toGk J hJ).Z = D.Z := rfl
  have e6 : (A.toGk J hJ).Y = Yset D J := rfl
  rw [e1, e2, e3, e4, e5, e6] at h
  have hZ := card_Z_le (D := D)
  have hY := Nat.mul_le_mul_left (2 * A.C) (card_Yset_le J Pm hP)
  omega

lemma Pr_le (J : Clause ν → ℕ) (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl))
    (Pm : ℕ) (hPm : 1 ≤ Pm) (hP : ∀ i, D.π i ≤ Pm) : (A.toGk J hJ).Pr ≤ Pm ^ ν := by
  have e5 : (A.toGk J hJ).P = D.Z := rfl
  unfold GSys.Pr
  rw [e5]
  refine (Finset.prod_le_pow_card D.Z (fun p : ℕ => p) Pm ?_).trans ?_
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact hP i
  · exact Nat.pow_le_pow_right hPm (card_Z_le (D := D))

/-- **Z1 (bit length of every speed of the formula system).** -/
theorem size_speed_toGk_le (J : Clause ν → ℕ)
    (hJ : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (J Cl))
    (Pm : ℕ) (hPm : 1 ≤ Pm) (hP : ∀ i, D.π i ≤ Pm) (v : ℕ) (hv : v ∈ (A.toGk J hJ).V) :
    Nat.size v ≤ Nat.clog 3 (Bp A.C) * 2 + Nat.size (2 * A.C * A.M) + Nat.size A.h +
      (ν * Nat.size Pm + 1) + Nat.size A.M + Nat.size (Bp A.C) + 2 := by
  have h := LonelyCxGap.size_speed_le (A.toGk J hJ) v hv
  have e1 : (A.toGk J hJ).k = Nat.clog 3 (Bp A.C) := rfl
  have e2 : (A.toGk J hJ).N = 2 * A.C * A.M := rfl
  have e3 : (A.toGk J hJ).h = A.h := rfl
  have e4 : (A.toGk J hJ).M = A.M := rfl
  have e5 : (A.toGk J hJ).B = Bp A.C := rfl
  have e6 : (A.toGk J hJ).g = 3 := rfl
  have e7 : Nat.size 3 = 2 := by decide
  have hPr : Nat.size (A.toGk J hJ).Pr ≤ ν * Nat.size Pm + 1 :=
    (Nat.size_le_size (Pr_le A J hJ Pm hPm hP)).trans (LonelyCxGap.size_pow_le Pm ν)
  rw [e1, e2, e3, e4, e5, e6, e7] at h
  omega

end Bounds
end CNFParams
end LonelyNPGap2

/-! ## 3. Existence of the parameters (Stage Z2): the primes -/

namespace LonelyCxGap

/-- The variable primes: the `(2C+i)`-th prime (counting from `0`).  They exceed `2C`
(`Nat.add_two_le_nth_prime`) and are the `ν` primes after the first `2C`; the paper takes the first
`ν` primes above `2C`, which may be a few indices later: the construction only needs `ν` distinct
primes in `(2C, M/2]`. -/
noncomputable def pr (C i : ℕ) : ℕ := Nat.nth Nat.Prime (2 * C + i)

lemma pr_prime (C i : ℕ) : (pr C i).Prime := Nat.prime_nth_prime _

lemma pr_gt (C i : ℕ) : 2 * C < pr C i := by
  have := Nat.add_two_le_nth_prime (2 * C + i)
  unfold pr; omega

lemma pr_strictMono (C : ℕ) : StrictMono (pr C) := by
  intro a b hab
  unfold pr
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)

lemma pr_le_pr (C : ℕ) {a b : ℕ} (h : a ≤ b) : pr C a ≤ pr C b := (pr_strictMono C).monotone h

lemma pr_inj (C : ℕ) : Function.Injective (pr C) := (pr_strictMono C).injective

/-- Chebyshev: `π(2^j) ≥ n` once `n j + j + 1 ≤ 2^j` (from `Chebyshev.pi_ge`). -/
lemma le_pi_two_pow (j n : ℕ) (hj : 1 ≤ j) (h : n * j + j + 1 ≤ 2 ^ j) :
    n ≤ Nat.primeCounting (2 ^ j) := by
  have key := Chebyshev.pi_ge (2 ^ j)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log ((2 ^ j : ℕ) : ℝ) = j * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hden : 0 < Real.log ((2 ^ j : ℕ) : ℝ) := by rw [hlog]; positivity
  rw [div_le_iff₀ hden, hlog] at key
  have hle : Real.log (((2 ^ j : ℕ) : ℝ) + 1) ≤ (j + 1) * Real.log 2 := by
    have : (((2 ^ j : ℕ) : ℝ) + 1) ≤ 2 ^ (j + 1) := by
      push_cast
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    calc Real.log (((2 ^ j : ℕ) : ℝ) + 1) ≤ Real.log (2 ^ (j + 1)) :=
          Real.log_le_log (by positivity) this
      _ = (j + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hh : (n * j + j + 1 : ℝ) ≤ 2 ^ j := by exact_mod_cast h
  have hcast : (((2 ^ j : ℕ) : ℝ)) = 2 ^ j := by push_cast; ring
  have h2 : (n : ℝ) * (j * Real.log 2) ≤ ((2 ^ j : ℕ) : ℝ) * Real.log 2 - Real.log (((2 ^ j : ℕ) : ℝ) + 1) := by
    rw [hcast] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_right hh hl2.le]
  have h3 : (n : ℝ) * (j * Real.log 2) ≤ (Nat.primeCounting (2 ^ j) : ℝ) * (j * Real.log 2) :=
    h2.trans key
  have h4 : (n : ℝ) ≤ (Nat.primeCounting (2 ^ j) : ℝ) :=
    le_of_mul_le_mul_right h3 (by positivity)
  exact_mod_cast h4

/-- The bound of the `n`-th prime: `nth Prime n ≤ 2 (n+2) (2 size(n+1) + 1)` (an `O(n log n)`
bound, as in the paper). -/
theorem nth_prime_le (n : ℕ) : Nat.nth Nat.Prime n ≤ 2 * (n + 2) * (2 * Nat.size (n + 1) + 1) := by
  set n' := n + 1 with hn'
  set s := Nat.size n' with hs
  have hQ : ∃ j, 1 ≤ j ∧ (n' + 1) * j + 1 ≤ 2 ^ j := by
    refine ⟨2 * s + 2, by omega, ?_⟩
    have h1 : n' < 2 ^ s := Nat.lt_size_self n'
    have h2 : s ≤ n' := Nat.size_le.2 (Nat.lt_two_pow_self)
    have h3 : (n' + 1) ^ 2 ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : 2 ^ (2 * s + 2) = 4 * (2 ^ s) ^ 2 := by rw [pow_add, pow_mul']; ring
    rw [h4]
    nlinarith
  classical
  let j := Nat.find hQ
  have hj : 1 ≤ j ∧ (n' + 1) * j + 1 ≤ 2 ^ j := Nat.find_spec hQ
  have hjle : j ≤ 2 * s + 2 := by
    refine Nat.find_min' hQ ⟨by omega, ?_⟩
    have h1 : n' < 2 ^ s := Nat.lt_size_self n'
    have h2 : s ≤ n' := Nat.size_le.2 (Nat.lt_two_pow_self)
    have h3 : (n' + 1) ^ 2 ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : 2 ^ (2 * s + 2) = 4 * (2 ^ s) ^ 2 := by rw [pow_add, pow_mul']; ring
    rw [h4]
    nlinarith
  -- the prime counting function
  have hpi : n' ≤ Nat.primeCounting (2 ^ j) :=
    le_pi_two_pow j n' hj.1 (by nlinarith [hj.2])
  have hnth : Nat.nth Nat.Prime n < 2 ^ j + 1 := by
    rw [← Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime]
    show n < Nat.primeCounting' (2 ^ j + 1)
    exact Nat.lt_of_lt_of_le (show n < n' by omega) hpi
  -- the size of 2^j
  have hx : 2 ^ j ≤ 2 * (n' + 1) * (2 * s + 1) := by
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · have : j = 1 := by omega
      rw [this]; nlinarith [Nat.zero_le s, Nat.zero_le n']
    · have hmin : ¬ (1 ≤ (j - 1) ∧ (n' + 1) * (j - 1) + 1 ≤ 2 ^ (j - 1)) :=
        Nat.find_min hQ (by omega)
      have h1 : 2 ^ (j - 1) ≤ (n' + 1) * (j - 1) := by
        by_contra hc
        exact hmin ⟨by omega, by omega⟩
      have h2 : 2 ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : (n' + 1) * (j - 1) ≤ (n' + 1) * (2 * s + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [h2]
      nlinarith
  have : Nat.nth Nat.Prime n ≤ 2 ^ j := by omega
  exact this.trans hx

end LonelyCxGap

/-! ## 4. Existence of the parameters (Stage Z2): `M`, `h`, the formula data and `CNFParams` -/

namespace LonelyCxGap

open LonelyNPGap2

/-- `M`: the least power of `2` that is at least `max (128 C) (2 p_max)` (as `2^⌈log_2 ·⌉`). -/
noncomputable def Mp (C pm : ℕ) : ℕ := 2 ^ Nat.clog 2 (max (128 * C) (2 * pm))

lemma Mp_ge (C pm : ℕ) : max (128 * C) (2 * pm) ≤ Mp C pm :=
  Nat.le_pow_clog (by norm_num) _

lemma Mp_le (C pm : ℕ) (hC : 1 ≤ C) : Mp C pm ≤ 2 * max (128 * C) (2 * pm) := by
  have hy : 1 < max (128 * C) (2 * pm) := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have h1 : 2 ^ (Nat.clog 2 (max (128 * C) (2 * pm)) - 1) < max (128 * C) (2 * pm) := by
    simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hy
  have hpos : 0 < Nat.clog 2 (max (128 * C) (2 * pm)) := Nat.clog_pos (by norm_num) hy
  unfold Mp
  have : 2 ^ Nat.clog 2 (max (128 * C) (2 * pm)) =
      2 * 2 ^ (Nat.clog 2 (max (128 * C) (2 * pm)) - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

lemma Mp_prime_dvd (C pm p : ℕ) (hp : p.Prime) (h : p ∣ Mp C pm) : p = 2 := by
  unfold Mp at h
  have := hp.dvd_of_dvd_pow h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this

lemma exists_hp (n : ℕ) : ∃ p, p.Prime ∧ n ≤ p :=
  let ⟨p, h1, h2⟩ := Nat.exists_infinite_primes n; ⟨p, h2, h1⟩

/-- `h`: the least prime `≥ 4 C (2C+1) M`. -/
noncomputable def hp (C M : ℕ) : ℕ := Nat.find (exists_hp (4 * C * (2 * C + 1) * M))

lemma hp_prime (C M : ℕ) : (hp C M).Prime := (Nat.find_spec (exists_hp (4 * C * (2 * C + 1) * M))).1

lemma hp_ge (C M : ℕ) : 4 * C * (2 * C + 1) * M ≤ hp C M :=
  (Nat.find_spec (exists_hp (4 * C * (2 * C + 1) * M))).2

/-- Bertrand: `h ≤ 2 · 4 C (2C+1) M`. -/
lemma hp_le (C M : ℕ) (hC : 1 ≤ C) (hM : 1 ≤ M) : hp C M ≤ 2 * (4 * C * (2 * C + 1) * M) := by
  have hn : 4 * C * (2 * C + 1) * M ≠ 0 := by positivity
  obtain ⟨p, hp1, hp2, hp3⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * C * (2 * C + 1) * M) hn
  exact (Nat.find_min' (exists_hp (4 * C * (2 * C + 1) * M)) ⟨hp1, hp2.le⟩).trans hp3

lemma pr_ne_two (C : ℕ) (hC : 8 ≤ C) (i : ℕ) : pr C i ≠ 2 := by
  have := pr_gt C i; omega

/-- The formula data for a set of clauses on `ν` variables, with variable primes `pr C i`. -/
noncomputable def cnfD (ν C : ℕ) (hC1 : 1 ≤ C) (Φ : Finset (Clause ν)) (hne : ∀ Cl ∈ Φ, Cl.Nonempty)
    (hdist : ∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l') : CNFData ν where
  π i := pr C i.val
  hprime i := pr_prime C i.val
  hge3 i := by have := pr_gt C i.val; omega
  hinj := fun a b h => Fin.ext (pr_inj C h)
  Φ := Φ
  hne := hne
  hdist := hdist

/-- **Z2.**  The parameters `C, M, h` of the paper (with `C ≥ 8`) satisfy every hypothesis of
`CNFParams`: `M` a power of 2 with `M ≥ 128 C` and `M ≥ 2 p_max`, `h` a prime `≥ 4C(2C+1)M`,
`2C < p_i`, `p_i ∤ M`, `3 ∤ M`. -/
noncomputable def mkParams (ν C : ℕ) (hC : 8 ≤ C) (Φ : Finset (Clause ν)) (hne : ∀ Cl ∈ Φ, Cl.Nonempty)
    (hdist : ∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l')
    (hcl : ∀ Cl ∈ Φ, Cl.card ≤ 3) : CNFParams (cnfD ν C (by omega) Φ hne hdist) where
  C := C
  M := Mp C (pr C ν)
  h := hp C (Mp C (pr C ν))
  hC := hC
  hM := (Nat.le_max_left _ _).trans (Mp_ge _ _)
  hh := hp_prime _ _
  hhb := hp_ge _ _
  hπ := fun i => ⟨pr_gt C i.val, (Nat.mul_le_mul_left 2 (pr_le_pr C (le_of_lt i.2))).trans
    ((Nat.le_max_right _ _).trans (Mp_ge _ _))⟩
  hπM := fun i hd => by
    exact pr_ne_two C hC i.val (Mp_prime_dvd _ _ _ (pr_prime C i.val) hd)
  h3M := fun hd => by
    have := Mp_prime_dvd _ _ _ Nat.prime_three hd
    omega
  hcl := hcl

end LonelyCxGap

/-! ## 5. The sizes for the paper's parameters (Stage Z1 + Z2)

Write `σ = size C + 1` (about `log_2 C`).  For `8 ≤ C`, `ν ≤ C` variables and `m ≤ C` clauses we get
`p_max ≤ 24 C σ`, `M ≤ 256 C σ`, `h ≤ 6144 C^3 σ`, `⌈log_3 B'⌉ ≤ 2 C σ`, hence
`|V| ≤ 5000 C^3 σ^2`: the bound `O(C^3 log^2 C)` of the paper, with explicit constants. -/

namespace LonelyCxGap

lemma size_C_ge (C : ℕ) (hC : 8 ≤ C) : 4 ≤ Nat.size C := by
  have : Nat.size 8 ≤ Nat.size C := Nat.size_le_size hC
  have e : Nat.size 8 = 4 := by decide
  omega

/-- `p_max = nth Prime (2C + ν) ≤ 24 C σ`. -/
theorem pr_le_24 (C ν : ℕ) (hC : 8 ≤ C) (hν : ν ≤ C) : pr C ν ≤ 24 * C * (Nat.size C + 1) := by
  have h1 := nth_prime_le (2 * C + ν)
  have hs := size_C_ge C hC
  have hCs : C < 2 ^ Nat.size C := Nat.lt_size_self C
  have hsz : Nat.size (2 * C + ν + 1) ≤ Nat.size C + 2 := by
    refine Nat.size_le.2 ?_
    have : 2 ^ (Nat.size C + 2) = 4 * 2 ^ Nat.size C := by rw [pow_add]; ring
    omega
  have a1 : 2 * C + ν + 2 ≤ 4 * C := by omega
  have a2 : 2 * Nat.size (2 * C + ν + 1) + 1 ≤ 3 * (Nat.size C + 1) := by omega
  unfold pr
  calc Nat.nth Nat.Prime (2 * C + ν) ≤ 2 * (2 * C + ν + 2) * (2 * Nat.size (2 * C + ν + 1) + 1) := h1
    _ ≤ 2 * (4 * C) * (3 * (Nat.size C + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 a1) a2
    _ = 24 * C * (Nat.size C + 1) := by ring

theorem Mp_le_256 (C ν : ℕ) (hC : 8 ≤ C) (hν : ν ≤ C) :
    Mp C (pr C ν) ≤ 256 * C * (Nat.size C + 1) := by
  have h1 := Mp_le C (pr C ν) (by omega)
  have h2 := pr_le_24 C ν hC hν
  have hs := size_C_ge C hC
  have hCs : C * 1 ≤ C * (Nat.size C + 1) := Nat.mul_le_mul_left _ (by omega)
  have : max (128 * C) (2 * pr C ν) ≤ 128 * C * (Nat.size C + 1) := by
    refine max_le (by nlinarith) ?_
    nlinarith
  nlinarith

theorem hp_le_6144 (C ν : ℕ) (hC : 8 ≤ C) (hν : ν ≤ C) :
    hp C (Mp C (pr C ν)) ≤ 6144 * C ^ 3 * (Nat.size C + 1) := by
  have hM := Mp_le_256 C ν hC hν
  have hM1 : 1 ≤ Mp C (pr C ν) := (Nat.le_max_left _ _ |>.trans (Mp_ge C (pr C ν))).trans' (by omega)
  have h1 := hp_le C (Mp C (pr C ν)) (by omega) hM1
  set M := Mp C (pr C ν) with hMdef
  have h2 : 4 * C * (2 * C + 1) * M ≤ 4 * C * (3 * C) * (256 * C * (Nat.size C + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hM
  calc hp C M ≤ 2 * (4 * C * (2 * C + 1) * M) := h1
    _ ≤ 2 * (4 * C * (3 * C) * (256 * C * (Nat.size C + 1))) := Nat.mul_le_mul_left 2 h2
    _ = 6144 * C ^ 3 * (Nat.size C + 1) := by ring

/-- `B' = lcm (1..2C-1) ≤ 3^{2 C σ}`, so that `⌈log_3 B'⌉ ≤ 2 C σ`. -/
theorem Bp_le_pow (C : ℕ) (hC : 8 ≤ C) : Bp C ≤ 3 ^ (2 * C * (Nat.size C + 1)) := by
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 (2 * C - 1), i :=
    Finset.prod_pos (fun i hi => by have := (Finset.mem_Icc.1 hi).1; omega)
  have h1 : Bp C ≤ ∏ i ∈ Finset.Icc 1 (2 * C - 1), i :=
    Nat.le_of_dvd hpos (by unfold Bp; exact Finset.lcm_dvd_prod _ _)
  have h2 : ∏ i ∈ Finset.Icc 1 (2 * C - 1), i ≤ (2 * C) ^ (2 * C - 1) := by
    have := Finset.prod_le_pow_card (Finset.Icc 1 (2 * C - 1)) (fun i : ℕ => i) (2 * C)
      (fun i hi => by show i ≤ 2 * C; have := (Finset.mem_Icc.1 hi).2; omega)
    simpa using this
  have h3 : 2 * C ≤ 3 ^ (Nat.size C + 1) := by
    have : C < 2 ^ Nat.size C := Nat.lt_size_self C
    have : 2 ^ (Nat.size C + 1) ≤ 3 ^ (Nat.size C + 1) := Nat.pow_le_pow_left (by norm_num) _
    have e : 2 ^ (Nat.size C + 1) = 2 * 2 ^ Nat.size C := by rw [pow_succ]; ring
    omega
  have h4 : (2 * C) ^ (2 * C - 1) ≤ (3 ^ (Nat.size C + 1)) ^ (2 * C) :=
    calc (2 * C) ^ (2 * C - 1) ≤ (2 * C) ^ (2 * C) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (3 ^ (Nat.size C + 1)) ^ (2 * C) := Nat.pow_le_pow_left h3 _
  calc Bp C ≤ _ := h1.trans (h2.trans h4)
    _ = 3 ^ (2 * C * (Nat.size C + 1)) := by rw [← pow_mul]; congr 1; ring

theorem clog_Bp_le (C : ℕ) (hC : 8 ≤ C) : Nat.clog 3 (Bp C) ≤ 2 * C * (Nat.size C + 1) :=
  Nat.clog_le_of_le_pow (Bp_le_pow C hC)

end LonelyCxGap

open LonelyNPGap2 LonelyCxGap in
/-- **Z1 + Z2, cardinality and the gap statement together.**  For a 3-CNF formula with `ν ≤ C`
variables and at most `C` clauses (clauses of at most three literals on distinct variables), `8 ≤ C`,
the parameters of the paper exist (`mkParams`) and give a set of speeds `V` with
`Sat ⇒ ML(V) = 1/M`, `¬ Sat ⇒ ML(V) < 1/(C M)` and `|V| ≤ 5000 C^3 (size C + 1)^2`. -/
theorem gap_card (ν C : ℕ) (hC : 8 ≤ C) (hν : ν ≤ C) (Φ : Finset (Clause ν))
    (hne : ∀ Cl ∈ Φ, Cl.Nonempty)
    (hdist : ∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l')
    (hcl : ∀ Cl ∈ Φ, Cl.card ≤ 3) (hm : Φ.card ≤ C) :
    ∃ (A : CNFParams (cnfD ν C (by omega) Φ hne hdist)) (J : Clause ν → ℕ)
      (hJ : ∀ Cl ∈ Φ, ClauseOff (cnfD ν C (by omega) Φ hne hdist) A.C A.M A.h Cl (J Cl)),
      A.C = C ∧
      (Sat Φ → GSys.YesInst (A.toGk J hJ).V A.M) ∧ (¬ Sat Φ → GSys.NoInst (A.toGk J hJ).V A.M A.C) ∧
      (A.toGk J hJ).V.card ≤ 5000 * C ^ 3 * (Nat.size C + 1) ^ 2 := by
  set A := mkParams ν C hC Φ hne hdist hcl with hA
  obtain ⟨J, hJ, hy, hn⟩ := A.cnf_gapk
  refine ⟨A, J, hJ, rfl, hy, hn, ?_⟩
  have hs := size_C_ge C hC
  set σ := Nat.size C + 1 with hσ
  have hPm : ∀ i : Fin ν, (cnfD ν C (by omega) Φ hne hdist).π i ≤ 24 * C * σ :=
    fun i => (pr_le_pr C (le_of_lt i.2)).trans (pr_le_24 C ν hC hν)
  have hcard : (A.toGk J hJ).V.card ≤ (Nat.clog 3 (Bp C) + 1) * (2 * C * A.M) + (A.h - 1) / 2 + ν +
      2 * C * (ν * (24 * C * σ) + Φ.card) := A.card_V_toGk_le J hJ (24 * C * σ) hPm
  have hk : Nat.clog 3 (Bp C) ≤ 2 * C * σ := clog_Bp_le C hC
  have hM : A.M ≤ 256 * C * σ := Mp_le_256 C ν hC hν
  have hh : A.h ≤ 6144 * C ^ 3 * σ := hp_le_6144 C ν hC hν
  have hCC : A.C = C := rfl
  have hσ5 : 5 ≤ σ := by omega
  have hC1 : 1 ≤ C * σ := Nat.mul_pos (by omega) (by omega)
  set E := C ^ 3 * σ with hE
  have hCE : C ≤ E := by
    have : C ≤ C ^ 3 := Nat.le_self_pow (by norm_num) C
    nlinarith
  have hC2 : C ^ 2 ≤ E := by
    have : C ^ 2 ≤ C ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hk3 : Nat.clog 3 (Bp C) + 1 ≤ 3 * C * σ := by
    have : 2 * C * σ + C * σ = 3 * C * σ := by ring
    omega
  have hT1 : (Nat.clog 3 (Bp C) + 1) * (2 * C * A.M) ≤ 1536 * (E * σ) := by
    calc (Nat.clog 3 (Bp C) + 1) * (2 * C * A.M) ≤ (3 * C * σ) * (2 * C * (256 * C * σ)) :=
          Nat.mul_le_mul hk3 (Nat.mul_le_mul_left _ hM)
      _ = 1536 * (E * σ) := by rw [hE]; ring
  have hT2 : (A.h - 1) / 2 ≤ 3072 * E := by
    have : A.h ≤ 6144 * E := by rw [hE]; calc A.h ≤ 6144 * C ^ 3 * σ := hh
        _ = 6144 * (C ^ 3 * σ) := by ring
    omega
  have hT4 : 2 * C * (ν * (24 * C * σ) + Φ.card) ≤ 50 * E := by
    have h1 : ν * (24 * C * σ) ≤ C * (24 * C * σ) := Nat.mul_le_mul_right _ hν
    have h2 : 2 * C * (ν * (24 * C * σ) + Φ.card) ≤ 2 * C * (C * (24 * C * σ) + C) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * C * (C * (24 * C * σ) + C) = 48 * E + 2 * C ^ 2 := by rw [hE]; ring
    omega
  have hEσ : E ≤ E * σ := Nat.le_mul_of_pos_right _ (by omega)
  have hfin : 5000 * C ^ 3 * σ ^ 2 = 5000 * (E * σ) := by rw [hE]; ring
  rw [hfin]
  omega

namespace LonelyCxGap

lemma size_le_self (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

end LonelyCxGap

open LonelyNPGap2 LonelyCxGap in
/-- **Z1, bit length.**  For the parameters of the paper (`8 ≤ C`, `ν ≤ C`), every speed of the system
`toGk` has at most `16 C (size C + 1)` bits, for every choice of the offsets `J`. -/
theorem gap_bits (ν C : ℕ) (hC : 8 ≤ C) (hν : ν ≤ C) (Φ : Finset (Clause ν))
    (hne : ∀ Cl ∈ Φ, Cl.Nonempty)
    (hdist : ∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l')
    (hcl : ∀ Cl ∈ Φ, Cl.card ≤ 3)
    (J : Clause ν → ℕ)
    (hJ : ∀ Cl ∈ Φ, ClauseOff (cnfD ν C (by omega) Φ hne hdist) C
      (mkParams ν C hC Φ hne hdist hcl).M (mkParams ν C hC Φ hne hdist hcl).h Cl (J Cl))
    (v : ℕ) (hv : v ∈ ((mkParams ν C hC Φ hne hdist hcl).toGk J hJ).V) :
    Nat.size v ≤ 16 * C * (Nat.size C + 1) := by
  set A := mkParams ν C hC Φ hne hdist hcl with hA
  have hs := size_C_ge C hC
  set σ := Nat.size C + 1 with hσ
  have hPm : ∀ i : Fin ν, (cnfD ν C (by omega) Φ hne hdist).π i ≤ 24 * C * σ :=
    fun i => (pr_le_pr C (le_of_lt i.2)).trans (pr_le_24 C ν hC hν)
  have h : Nat.size v ≤ Nat.clog 3 (Bp C) * 2 + Nat.size (2 * C * A.M) + Nat.size A.h +
      (ν * Nat.size (24 * C * σ) + 1) + Nat.size A.M + Nat.size (Bp C) + 2 :=
    A.size_speed_toGk_le J hJ (24 * C * σ) (by nlinarith) hPm v hv
  have hk : Nat.clog 3 (Bp C) ≤ 2 * C * σ := clog_Bp_le C hC
  have hM : A.M ≤ 256 * C * σ := Mp_le_256 C ν hC hν
  have hh : A.h ≤ 6144 * C ^ 3 * σ := hp_le_6144 C ν hC hν
  have hσ5 : 5 ≤ σ := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = C * σ := ⟨_, rfl⟩
  have hX8 : 8 * σ ≤ X := by rw [hX]; exact Nat.mul_le_mul_right _ hC
  have hX5 : 5 * C ≤ X := by rw [hX]; nlinarith
  -- sizes of the building blocks
  have szσ : Nat.size σ ≤ σ := size_le_self σ
  have szM : Nat.size A.M ≤ 2 * σ + 8 := by
    have h1 := Nat.size_le_size hM
    have h2 := size_mul_le (256 * C) σ
    have h3 := size_mul_le 256 C
    have e : Nat.size 256 = 9 := by decide
    omega
  have szN : Nat.size (2 * C * A.M) ≤ 3 * σ + 9 := by
    have h2 := size_mul_le (2 * C) A.M
    have h3 := size_mul_le 2 C
    have e : Nat.size 2 = 2 := by decide
    omega
  have szh : Nat.size A.h ≤ 4 * σ + 11 := by
    have h1 := Nat.size_le_size hh
    have h2 := size_mul_le (6144 * C ^ 3) σ
    have h3 := size_mul_le 6144 (C ^ 3)
    have h4 := size_pow_le C 3
    have e : Nat.size 6144 = 13 := by decide
    omega
  have szPm : Nat.size (24 * C * σ) ≤ 2 * σ + 5 := by
    have h2 := size_mul_le (24 * C) σ
    have h3 := size_mul_le 24 C
    have e : Nat.size 24 = 5 := by decide
    omega
  have hνP : ν * Nat.size (24 * C * σ) ≤ 2 * X + 5 * C := by
    calc ν * Nat.size (24 * C * σ) ≤ C * (2 * σ + 5) := Nat.mul_le_mul hν szPm
      _ = 2 * X + 5 * C := by rw [hX]; ring
  have szBp : Nat.size (Bp C) ≤ 4 * X + 1 := by
    have h1 : Nat.size (Bp C) ≤ Nat.size (3 ^ (2 * C * σ)) := Nat.size_le_size (Bp_le_pow C hC)
    have h2 := size_pow_le 3 (2 * C * σ)
    have e : Nat.size 3 = 2 := by decide
    rw [e] at h2
    have e2 : 2 * C * σ * 2 = 4 * X := by rw [hX]; ring
    omega
  have hk2 : Nat.clog 3 (Bp C) * 2 ≤ 4 * X := by
    have : 2 * C * σ = 2 * X := by rw [hX]; ring
    omega
  have e16 : 16 * C * σ = 16 * X := by rw [hX]; ring
  omega

#print axioms gap_bits
#print axioms gap_card
#print axioms LonelyNPGap2.CNFParams.cnf_gapk
#print axioms LonelyCxGap.card_V_le
#print axioms LonelyCxGap.speed_le
#print axioms LonelyCxGap.size_speed_le
#print axioms LonelyNPGap2.CNFParams.card_V_toGk_le
#print axioms LonelyNPGap2.CNFParams.size_speed_toGk_le
#print axioms LonelyCxGap.nth_prime_le
#print axioms LonelyCxGap.mkParams
