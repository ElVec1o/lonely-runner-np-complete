import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPReg2

/-!
# Thresholds `c/(n+1)`: the regime theorem at the `Lonely` level (stage R3)

This file assembles the regime theorem for a fixed rational `c = c₁/c₂ > 1`, at the level of the
predicate `Lonely` (no complexity classes).  From a formula `Φ` in conjunctive normal form (clauses
with distinct variables and at most three literals) and the fixed data of `c` (see
`LonelyNPReg2.FixedData`) it builds an explicit finite set `V` of positive integers, with
`M = h - 1`, `h = Q^⌈log_Q X₀⌉` the explicit modulus, such that

* `|V| + 1 = c M` exactly (padding by the speeds `j_r L`, `j_r = M + r + ⌊(r-1)/K⌋`),
* `Φ` satisfiable gives that `V` is `1/M = c/(|V|+1)`-lonely,
* `Φ` unsatisfiable gives that `V` is not `(1/M - 1/M³)`-lonely,
* `V` is never `δ`-lonely for `1/M < δ ≤ 1` (the clock).

The size claim `M + 1 < Q · max(B³+2, 2c₂(J + νB + m + 2) + 1)` is proved for any bound `B` on the
primes.  Polynomial-time computability is not addressed here.
-/

open Finset LonelyNP LonelyNPRegime LonelyNPReg2

namespace LonelyNPReg2b

/-! ### Counting the reference units -/

/-- The first reference family has at most `φ(h)/2 - 1` elements. -/
theorem units_count (h : ℕ) (hh : 5 ≤ h) :
    2 * ((range h).filter (fun b => 2 ≤ b ∧ 2 * b < h ∧ Nat.Coprime b h)).card + 2 ≤ Nat.totient h := by
  set B := (range h).filter (fun b => 2 ≤ b ∧ 2 * b < h ∧ Nat.Coprime b h) with hB
  set B' := B.image (fun b => h - b) with hB'
  have hcardB' : B'.card = B.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 hx).2
    have hy' := (Finset.mem_filter.1 hy).2
    simp only at hxy
    omega
  have hd1 : Disjoint B B' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx'
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hb).2
    omega
  have hd2 : Disjoint (B ∪ B') ({1, h - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · have h1 := (Finset.mem_filter.1 hx).2
      omega
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      have h2 := (Finset.mem_filter.1 hb).2
      omega
  have hsub : (B ∪ B') ∪ ({1, h - 1} : Finset ℕ) ⊆ (range h).filter (fun a => h.Coprime a) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · have h1 := Finset.mem_filter.1 hx
        exact ⟨Finset.mem_range.1 h1.1, h1.2.2.2.symm⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        have h1 := Finset.mem_filter.1 hb
        have hbh := Finset.mem_range.1 h1.1
        refine ⟨by omega, ?_⟩
        have e1 : Nat.Coprime (h - b) b ↔ Nat.Coprime h b := Nat.coprime_sub_self_left (by omega)
        have e2 : Nat.Coprime (h - b) (b + (h - b)) ↔ Nat.Coprime (h - b) b :=
          Nat.coprime_add_self_right
        have e3 : b + (h - b) = h := by omega
        rw [e3] at e2
        exact (Nat.Coprime.symm (e2.2 (e1.2 h1.2.2.2.symm)))
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨by omega, Nat.coprime_one_right _⟩
      · refine ⟨by omega, ?_⟩
        have : Nat.Coprime (h - 1) h := by
          have e2 : Nat.Coprime (h - 1) (1 + (h - 1)) ↔ Nat.Coprime (h - 1) 1 :=
            Nat.coprime_add_self_right
          have e3 : 1 + (h - 1) = h := by omega
          rw [e3] at e2
          exact e2.2 (Nat.coprime_one_right _)
        exact this.symm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcardB'] at hc
  have h2 : ({1, h - 1} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair]; omega
  rw [h2] at hc
  have := Nat.totient_eq_card_coprime h
  omega


/-! ### The padding speeds `j_r L` -/

/-- `j_r = M + r + ⌊(r-1)/K⌋` with `K = M - 1`. -/
def jr (M r : ℕ) : ℕ := M + r + (r - 1) / (M - 1)

lemma jr_gt (M r : ℕ) (hr : 1 ≤ r) : M < jr M r := by
  unfold jr
  generalize (r - 1) / (M - 1) = q
  omega

/-- The `j_r` are not divisible by `M`: `j_r = (u+1) M + w + 1` with `0 ≤ w < K`. -/
lemma jr_not_dvd (M r : ℕ) (hM : 2 ≤ M) (hr : 1 ≤ r) : ¬ M ∣ jr M r := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  have hK : 0 < K := by omega
  unfold jr
  simp only [Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (r - 1) K
  have hw : (r - 1) % K < K := Nat.mod_lt _ hK
  set u := (r - 1) / K with hu
  set w := (r - 1) % K with hw'
  have e : K + 1 + r + u = (K + 1) * (u + 1) + (w + 1) := by
    have : r = K * u + w + 1 := by omega
    rw [this]; ring
  rw [e]
  intro hd
  have h1 := (Nat.dvd_add_right (dvd_mul_right (K + 1) (u + 1))).1 hd
  have := Nat.le_of_dvd (by omega) h1
  omega

lemma jr_lt (M r r' : ℕ) (h : r < r') (hr : 1 ≤ r) : jr M r < jr M r' := by
  unfold jr
  have := Nat.div_le_div_right (c := M - 1) (show r - 1 ≤ r' - 1 by omega)
  generalize (r - 1) / (M - 1) = q at *
  generalize (r' - 1) / (M - 1) = q' at *
  omega

lemma jr_injOn (M a : ℕ) : Set.InjOn (jr M) (Finset.Icc 1 a : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (jr_lt M x y h hx.1).ne
  · exact h
  · exact absurd hxy (jr_lt M y x h hy.1).ne'

/-! ### Facts on the speed set of a system -/

namespace RSysFacts

variable (S : RSys)

/-- Every speed of `V(S)` is smaller than `M L`. -/
lemma lt_ML (v : ℕ) (hv : v ∈ S.V) : v < S.M * S.L := by
  have hL := S.L_pos
  have hPr := S.Pr_pos
  have hM := S.hM
  have hLd : S.L = (S.M + 1) * S.Pr := rfl
  rcases (S.mem_V_iff v).1 hv with ⟨j, hj1, hj2, rfl⟩ | ⟨b, hb2, hb3, hb4, rfl⟩ |
    ⟨l, hl1, hl2, hl3, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨rq, hrq, rfl⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) hL
  · have : b * S.M * S.Pr = b * (S.M * S.Pr) := by ring
    have h2 : S.M * S.L = (S.M + 1) * (S.M * S.Pr) := by rw [hLd]; ring
    rw [this, h2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) hPr)
  · have h1 : (S.M + 1) / l < S.M + 1 := Nat.div_lt_self (by omega) hl2.one_lt
    have : S.M * ((S.M + 1) / l) * S.Pr = ((S.M + 1) / l) * (S.M * S.Pr) := by ring
    have h2 : S.M * S.L = (S.M + 1) * (S.M * S.Pr) := by rw [hLd]; ring
    rw [this, h2]
    exact Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (by omega) hPr)
  · have hpP := S.hZP hp
    have hp2 := (S.hPp p hpP).one_lt
    have h1 : S.Pr / p < S.Pr := Nat.div_lt_self hPr hp2
    have : S.M * (S.M + 1) * (S.Pr / p) = (S.Pr / p) * (S.M * (S.M + 1)) := by ring
    have h2 : S.M * S.L = S.Pr * (S.M * (S.M + 1)) := by rw [hLd]; ring
    rw [this, h2]
    exact Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (by omega) (by omega))
  · obtain ⟨hQ, h2q, hqM, hcop⟩ := S.hXq rq hrq
    have hq0 : 0 < rq.2 := by omega
    have hsp := cfun_spec (S.M + 1) rq.1 rq.2 (by omega) hq0 (S.coprime_h_q rq hrq) hcop
    have hdv := S.q_dvd_Pr rq hrq
    obtain ⟨f, hf⟩ := hdv
    have hfdiv : S.Pr / rq.2 = f := by rw [hf]; exact Nat.mul_div_cancel_left f hq0
    rw [hfdiv]
    have hfpos : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h0 | h0
      · rw [h0] at hf; omega
      · exact h0
    have hc := hsp.2.1
    have : cfun (S.M + 1) rq.1 rq.2 * S.M * f < (S.M + 1) * rq.2 * S.M * f := by
      apply Nat.mul_lt_mul_of_pos_right _ hfpos
      exact Nat.mul_lt_mul_of_pos_right hc (by omega)
    refine lt_of_lt_of_le this (le_of_eq ?_)
    rw [hLd, hf]; ring

/-- Cardinality of `V(S)`: clock, reference, `Z` and `X` families. -/
lemma card_V_le :
    S.V.card ≤ (S.M - 1) +
      (((range (S.M + 1)).filter (fun b => 2 ≤ b ∧ 2 * b < S.M + 1 ∧ Nat.Coprime b (S.M + 1))).card +
        (((S.M + 1).divisors.filter (fun l => l.Prime ∧ l < S.M + 1))).card) +
      S.Z.card + S.X.card := by
  unfold RSys.V RSys.Vclock RSys.Vref RSys.VZ RSys.VX
  have c1 : ((Finset.Icc 1 (S.M - 1)).image (fun j => j * S.L)).card ≤ S.M - 1 := by
    refine (Finset.card_image_le).trans ?_
    simp
  have c2 : ((((range (S.M + 1)).filter (fun b => 2 ≤ b ∧ 2 * b < S.M + 1 ∧
        Nat.Coprime b (S.M + 1))).image (fun b => b * S.M * S.Pr)) ∪
      (((S.M + 1).divisors.filter (fun l => l.Prime ∧ l < S.M + 1)).image
        (fun l => S.M * ((S.M + 1) / l) * S.Pr))).card ≤
      ((range (S.M + 1)).filter (fun b => 2 ≤ b ∧ 2 * b < S.M + 1 ∧ Nat.Coprime b (S.M + 1))).card +
        (((S.M + 1).divisors.filter (fun l => l.Prime ∧ l < S.M + 1))).card := by
    refine (Finset.card_union_le _ _).trans ?_
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have c3 : (S.Z.image (fun p => S.M * (S.M + 1) * (S.Pr / p))).card ≤ S.Z.card := Finset.card_image_le
  have c4 : (S.X.image (fun rq => cfun (S.M + 1) rq.1 rq.2 * S.M * (S.Pr / rq.2))).card ≤ S.X.card :=
    Finset.card_image_le
  have key : ∀ (s t : Finset ℕ) (a b : ℕ), s.card ≤ a → t.card ≤ b → (s ∪ t).card ≤ a + b :=
    fun s t a b hs ht => (Finset.card_union_le s t).trans (Nat.add_le_add hs ht)
  exact key _ _ _ _ (key _ _ _ _ (key _ _ _ _ c1 c2) c3) c4

end RSysFacts


/-! ### The construction for a formula -/

section Main

variable (F : FixedData) {ν : ℕ} (D : CNFData ν)

/-- The largest prime used for a variable. -/
def pmax : ℕ := Finset.univ.sup D.π

/-- `E₀ = ∑ (p_i - 2) + m`. -/
def E0 : ℕ := ∑ i, (D.π i - 2) + D.Φ.card

/-- `X₀ = max(p_ν³ + 2, 2 c₂ (J + E₀ + 2) + 1)`. -/
def X0 : ℕ := max (pmax D ^ 3 + 2) (2 * F.c2 * (F.J + E0 D + 2) + 1)

lemma X0_ge : 7 ≤ X0 F D := by
  have h1 := F.hc2
  have h2 := F.J_pos
  have : 6 ≤ 2 * F.c2 * (F.J + E0 D + 2) := by nlinarith
  unfold X0
  have := le_max_right (pmax D ^ 3 + 2) (2 * F.c2 * (F.J + E0 D + 2) + 1)
  omega

lemma pi_le_pmax (i : Fin ν) : D.π i ≤ pmax D := Finset.le_sup (f := D.π) (Finset.mem_univ i)

/-- Size bound for `X₀` from a bound `B` on the primes. -/
lemma X0_le (B : ℕ) (hB : ∀ i, D.π i ≤ B) :
    X0 F D ≤ max (B ^ 3 + 2) (2 * F.c2 * (F.J + ν * B + D.Φ.card + 2) + 1) := by
  have h1 : pmax D ≤ B := Finset.sup_le (fun i _ => hB i)
  have h2 : ∑ i, (D.π i - 2) ≤ ν * B := by
    calc ∑ i, (D.π i - 2) ≤ ∑ _i : Fin ν, B :=
          Finset.sum_le_sum (fun i _ => by have := hB i; omega)
      _ = ν * B := by simp
  have h3 : E0 D ≤ ν * B + D.Φ.card := by unfold E0; omega
  unfold X0
  apply max_le_max
  · have := Nat.pow_le_pow_left h1 3
    omega
  · have : 2 * F.c2 * (F.J + E0 D + 2) ≤ 2 * F.c2 * (F.J + ν * B + D.Φ.card + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- Core of the regime theorem for a given `M` with `M + 1 = h`. -/
theorem regime_core (hl : ∀ i, D.π i ∉ F.ls) (hw : ∀ C ∈ D.Φ, C.card ≤ 3)
    (M : ℕ) (hMh : M + 1 = F.hOf (X0 F D)) :
    ∃ V : Finset ℕ, 4 ≤ M ∧ F.c2 ∣ M ∧ V.card + 1 = F.c1 * (M / F.c2) ∧ M + 1 < F.Q * X0 F D ∧
      (Sat D.Φ → Lonely V (1 / (M : ℝ))) ∧
      (¬ Sat D.Φ → ¬ Lonely V (1 / (M : ℝ) - 1 / (M : ℝ) ^ 3)) ∧
      (∀ δ : ℝ, 1 / (M : ℝ) < δ → δ ≤ 1 → ¬ Lonely V δ) := by
  have hX7 := X0_ge F D
  have hX2 : 2 ≤ X0 F D := by omega
  have hXle : X0 F D ≤ M + 1 := by rw [hMh]; exact F.le_hOf _
  have hM4 : 4 ≤ M := by omega
  have hπh : ∀ i, ¬ D.π i ∣ M + 1 := by
    intro i hd
    rw [hMh] at hd
    exact hl i (F.mem_ls_of_dvd _ hX2 _ (D.hprime i) hd)
  have hp3 : pmax D ^ 3 + 2 ≤ X0 F D := le_max_left _ _
  have hπM : ∀ i, D.π i + 1 ≤ M := by
    intro i
    have h1 := pi_le_pmax D i
    have h2 : pmax D ≤ pmax D ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hq : ∀ C ∈ D.Φ, D.qC C + 1 ≤ M := by
    intro C hC
    obtain ⟨l, hlC⟩ := D.hne C hC
    have hpl : 3 ≤ pmax D := le_trans (D.hge3 l.1) (pi_le_pmax D l.1)
    have h1 : D.qC C ≤ pmax D ^ C.card := by
      unfold CNFData.qC
      exact Finset.prod_le_pow_card _ _ _ (fun l _ => pi_le_pmax D l.1)
    have h2 : pmax D ^ C.card ≤ pmax D ^ 3 :=
      Nat.pow_le_pow_right (by omega) (hw C hC)
    omega
  set S := D.toSys M hM4 hπh hπM hq with hS
  have hSM : S.M = M := rfl
  -- cardinality of the unpadded set
  have hcard := RSysFacts.card_V_le S
  have hB1 := units_count (M + 1) (by omega)
  have hB2 : (((S.M + 1).divisors.filter (fun l => l.Prime ∧ l < S.M + 1))).card ≤ F.J := by
    unfold FixedData.J
    apply Finset.card_le_card
    intro l hl'
    rw [Finset.mem_filter, Nat.mem_divisors] at hl'
    exact F.mem_ls_of_dvd _ hX2 l hl'.2.1 (by rw [← hMh]; exact hl'.1.1)
  have hZc : S.Z.card ≤ ν := by
    show D.Z.card ≤ ν
    unfold CNFData.Z
    calc (Finset.univ.image D.π).card ≤ (Finset.univ : Finset (Fin ν)).card := Finset.card_image_le
      _ = ν := by simp
  have hXc : S.X.card ≤ ∑ i, (D.π i - 3) + D.Φ.card := by
    show D.X.card ≤ _
    unfold CNFData.X
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    refine Finset.card_biUnion_le.trans ?_
    apply Finset.sum_le_sum
    intro i _
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Icc]
    have := D.hge3 i
    omega
  have hZX : S.Z.card + S.X.card ≤ E0 D := by
    have h1 : ν ≤ ∑ i : Fin ν, 1 := by simp
    have h2 : ∑ i, (D.π i - 3) + ∑ i : Fin ν, 1 ≤ ∑ i, (D.π i - 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have := D.hge3 i
      omega
    unfold E0
    have h3 : ∑ i : Fin ν, 1 = ν := by simp
    omega
  have hfinal : S.V.card ≤ (M - 1) + (((range (M + 1)).filter
      (fun b => 2 ≤ b ∧ 2 * b < M + 1 ∧ Nat.Coprime b (M + 1))).card + F.J) + E0 D := by
    have := hcard
    rw [hSM] at this hB2
    omega
  -- the arithmetic
  have hphi : Nat.totient (M + 1) * F.c2 < (M + 1) * F.m' := by
    rw [hMh]; exact F.totient_hOf_lt _ hX2
  have hE : 2 * F.c2 * (F.J + E0 D + 2) ≤ (M + 1) - 1 := by
    have := le_max_right (pmax D ^ 3 + 2) (2 * F.c2 * (F.J + E0 D + 2) + 1)
    have h2 : X0 F D = max (pmax D ^ 3 + 2) (2 * F.c2 * (F.J + E0 D + 2) + 1) := rfl
    omega
  have harith := FixedData.count_arith F.c1 F.c2 F.m' (M + 1)
    (((range (M + 1)).filter (fun b => 2 ≤ b ∧ 2 * b < M + 1 ∧ Nat.Coprime b (M + 1))).card)
    F.J (E0 D) (Nat.totient (M + 1)) F.m'_pos F.m'_le_c2 F.m'_le_d F.hc hB1 hphi hE (by omega)
  simp only [Nat.add_sub_cancel] at harith
  have hdvd : F.c2 ∣ M := by
    have := F.c2_dvd_hOf_sub_one _ hX2
    rw [← hMh] at this
    simpa using this
  obtain ⟨u, hu⟩ := hdvd
  have hc2 := F.hc2
  have hVle : S.V.card + 1 ≤ F.c1 * u := by
    have h1 : F.c2 * (S.V.card + 1) ≤ F.c1 * M := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) harith
      omega
    rw [hu] at h1
    have h2 : F.c2 * (S.V.card + 1) ≤ F.c2 * (F.c1 * u) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 hc2
  -- padding
  set a := F.c1 * u - 1 - S.V.card with ha
  set J' : Finset ℕ := (Finset.Icc 1 a).image (jr M) with hJ'
  have hJ'c : J'.card = a := by
    rw [hJ', Finset.card_image_of_injOn (jr_injOn M a)]; simp
  have hJ'M : ∀ j ∈ J', ¬ S.M ∣ j := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_Icc] at hr
    exact jr_not_dvd M r (by omega) hr.1
  have hLpos := S.L_pos
  have hpadc : (S.pad J').card = a := by
    unfold RSys.pad
    rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_right hLpos hxy), hJ'c]
  have hdisj : Disjoint S.V (S.pad J') := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_Icc] at hr
    have h1 := RSysFacts.lt_ML S _ hv
    have h2 : M < jr M r := jr_gt M r hr.1
    have h3 : S.M * S.L ≤ jr M r * S.L := Nat.mul_le_mul_right _ h2.le
    omega
  refine ⟨S.V ∪ S.pad J', hM4, ⟨u, hu⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hpadc, hu, Nat.mul_div_cancel_left _ hc2]
    omega
  · have := F.hOf_lt (X0 F D) hX2
    rw [← hMh] at this
    exact this
  · intro hs
    obtain ⟨x, hx⟩ := D.sat_iff_solves.1 hs
    exact S.pad_complete x hx J' hJ'M
  · intro hs hl'
    apply hs
    by_contra hns
    apply S.pad_sound J' (fun ⟨x, hx⟩ => hns (D.sat_iff_solves.2 ⟨x, hx⟩)) hl'
  · intro δ h1 h2 hl'
    exact S.not_lonely_above δ h1 h2 (lonely_mono Finset.subset_union_left hl')


/-- Lowering the threshold keeps a set lonely. -/
lemma lonely_down {V : Finset ℕ} {δ δ' : ℝ} (h : Lonely V δ) (hd : δ' ≤ δ) : Lonely V δ' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun v hv => hd.trans (ht v hv)⟩

/-- **The regime theorem at the `Lonely` level.**  With `c = c₁/c₂`, `n = |V|`: `n + 1 = c M`,
`c/(n+1) = 1/M`, the formula is satisfiable iff `V` is `c/(n+1)`-lonely, an unsatisfiable formula
gives a set that is not `(c/(n+1) - c³/(n+1)³)`-lonely, and `V` is never `δ`-lonely for
`c/(n+1) < δ ≤ 1`.  The modulus satisfies `M + 1 < Q · max(B³+2, 2c₂(J+νB+m+2)+1)` for any bound
`B` on the primes. -/
theorem regime_threshold (hl : ∀ i, D.π i ∉ F.ls) (hw : ∀ C ∈ D.Φ, C.card ≤ 3)
    (B : ℕ) (hB : ∀ i, D.π i ≤ B) :
    ∃ (V : Finset ℕ) (M : ℕ), 4 ≤ M ∧
      M + 1 < F.Q * max (B ^ 3 + 2) (2 * F.c2 * (F.J + ν * B + D.Φ.card + 2) + 1) ∧
      ((V.card : ℝ) + 1) = ((F.c1 : ℝ) / F.c2) * M ∧
      ((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1) = 1 / (M : ℝ) ∧
      (Sat D.Φ ↔ Lonely V (((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1))) ∧
      (¬ Sat D.Φ → ¬ Lonely V (((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1) -
        ((F.c1 : ℝ) / F.c2) ^ 3 / ((V.card : ℝ) + 1) ^ 3)) ∧
      (∀ δ : ℝ, ((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1) < δ → δ ≤ 1 → ¬ Lonely V δ) := by
  have hX2 : 2 ≤ X0 F D := by have := X0_ge F D; omega
  have hpos : 0 < F.hOf (X0 F D) := F.hOf_pos _ hX2
  obtain ⟨V, hM4, hdvd, hcard, hsize, hyes, hno, hup⟩ :=
    regime_core F D hl hw (F.hOf (X0 F D) - 1) (by omega)
  set M := F.hOf (X0 F D) - 1 with hM
  have hc2 : (F.c2 : ℝ) ≠ 0 := by exact_mod_cast F.hc2.ne'
  have hc1 : (F.c1 : ℝ) ≠ 0 := by exact_mod_cast (by have := F.hc; omega : F.c1 ≠ 0)
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  obtain ⟨u, hu⟩ := hdvd
  have h1 : ((V.card : ℝ) + 1) = (F.c1 : ℝ) * u := by
    exact_mod_cast (by rw [hcard, hu, Nat.mul_div_cancel_left _ F.hc2] : V.card + 1 = F.c1 * u)
  have hMu : (M : ℝ) = F.c2 * u := by exact_mod_cast hu
  have hu0 : (u : ℝ) ≠ 0 := by
    intro h0; apply hM0; rw [hMu, h0]; ring
  have hn : ((V.card : ℝ) + 1) = ((F.c1 : ℝ) / F.c2) * M := by
    rw [h1, hMu]; field_simp
  have hk : ((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1) = 1 / (M : ℝ) := by
    rw [hn]; field_simp
  have hk3 : ((F.c1 : ℝ) / F.c2) ^ 3 / ((V.card : ℝ) + 1) ^ 3 = 1 / (M : ℝ) ^ 3 := by
    rw [hn]; field_simp
  refine ⟨V, M, hM4, ?_, hn, hk, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hsize (Nat.mul_le_mul_left _ (X0_le F D B hB))
  · rw [hk]
    refine ⟨hyes, fun hl' => ?_⟩
    by_contra hns
    have hpos3 : (0 : ℝ) ≤ 1 / (M : ℝ) ^ 3 := by positivity
    exact hno hns (lonely_down hl' (by linarith))
  · rw [hk, hk3]; exact hno
  · rw [hk]; exact hup

end Main

/-- **The regime theorem for formulas.**  For the fixed data of `c = c₁/c₂` and every formula `Φ`
in conjunctive normal form on `ν` variables whose clauses are nonempty, have pairwise distinct
variables and at most three literals, there is a finite set `V` of positive integers (with
`M = h - 1`, `h = Q^⌈log_Q X₀⌉`, the primes of the variables being `ν` odd primes outside the `ℓ`'s
and below `4(ν+J+7)²`) such that `|V| + 1 = c M`, `c/(|V|+1) = 1/M`, `Φ` is satisfiable iff
`V` is `c/(|V|+1)`-lonely, an unsatisfiable `Φ` gives a set that is not
`(c/(|V|+1) - c³/(|V|+1)³)`-lonely, and `V` is not `δ`-lonely for `c/(|V|+1) < δ ≤ 1`. -/
theorem regime_formula (F : FixedData) {ν : ℕ} (Φ : Finset (Clause ν))
    (hne : ∀ C ∈ Φ, C.Nonempty) (hdist : ∀ C ∈ Φ, ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l = l')
    (hw : ∀ C ∈ Φ, C.card ≤ 3) :
    ∃ (V : Finset ℕ) (M : ℕ), 4 ≤ M ∧
      M + 1 < F.Q * max ((4 * (ν + F.J + 7) ^ 2) ^ 3 + 2)
        (2 * F.c2 * (F.J + ν * (4 * (ν + F.J + 7) ^ 2) + Φ.card + 2) + 1) ∧
      ((V.card : ℝ) + 1) = ((F.c1 : ℝ) / F.c2) * M ∧
      ((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1) = 1 / (M : ℝ) ∧
      (Sat Φ ↔ Lonely V (((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1))) ∧
      (¬ Sat Φ → ¬ Lonely V (((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1) -
        ((F.c1 : ℝ) / F.c2) ^ 3 / ((V.card : ℝ) + 1) ^ 3)) ∧
      (∀ δ : ℝ, ((F.c1 : ℝ) / F.c2) / ((V.card : ℝ) + 1) < δ → δ ≤ 1 → ¬ Lonely V δ) := by
  obtain ⟨T, hTc, hT⟩ := exists_small_odd_primes ν F.J F.ls le_rfl
  let π : Fin ν → ℕ := fun i => T.orderEmbOfFin hTc i
  have hπT : ∀ i, π i ∈ T := fun i => Finset.orderEmbOfFin_mem T hTc i
  let D : CNFData ν :=
    { π := π
      hprime := fun i => (hT _ (hπT i)).1
      hge3 := fun i => by
        have h1 := (hT _ (hπT i)).1.two_le
        have h2 := (hT _ (hπT i)).2.1
        omega
      hinj := (T.orderEmbOfFin hTc).injective
      Φ := Φ
      hne := hne
      hdist := hdist }
  exact regime_threshold F D (fun i => (hT _ (hπT i)).2.2.1) hw (4 * (ν + F.J + 7) ^ 2)
    (fun i => (hT _ (hπT i)).2.2.2.le)

/-- Non-vacuity control: the fixed data for `c = 2` (`ℓ = 3`). -/
def fixedData_two : FixedData where
  c1 := 2
  c2 := 1
  hc2 := by norm_num
  hc := by norm_num
  ls := {3}
  hprime := by intro l hl; rw [Finset.mem_singleton] at hl; subst hl; norm_num
  hndvd := by intro l hl; rw [Finset.mem_singleton] at hl; subst hl; norm_num
  hdens := by norm_num

example : (fixedData_two.J = 1) ∧ (fixedData_two.P = 3) ∧ (fixedData_two.Q = 3) := by
  refine ⟨by decide, by decide, by decide⟩

#print axioms fixedData_two
#print axioms regime_core
#print axioms regime_threshold
#print axioms regime_formula
#print axioms RSysFacts.lt_ML
#print axioms RSysFacts.card_V_le
#print axioms units_count
#print axioms jr_not_dvd

end LonelyNPReg2b
