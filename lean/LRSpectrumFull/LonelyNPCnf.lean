/-
# Per-state families: the alphabet of at most eight residues

Companion to `LonelyNPNS2b` / `LonelyNPNS2c`.  The offset lemma `offset1` and the existence lemma
`exists_offsets` of the per-state construction take, for every exclusion `(r, q)`, a finite set `D`
of at most eight residues that contains `r` and every pattern residue (an integer `x` that is `1` or
`2` modulo each exclusion prime, taken modulo `q`).  This file derives such a set `D` from the shape
of the exclusion, as the paper does.

Contents.

* `alphabet_any` : for `q` a product of distinct primes of a set `Q` inside the exclusion primes `P`,
  a set `D` with at most `2^|Q| + 1` elements, containing `r`, covering all pattern residues modulo `q`.
  (A pattern residue modulo `q` is determined by the set of primes of `Q` at which `x` is `2`.)
* `alphabet_pat` : if `r` is itself a pattern residue on `Q`, the set can be taken with at most
  `2^|Q|` elements (`r` replaces its own pattern).
* `hD_of_shape` : exclusions with `|Q| <= 3` (and `r` a pattern residue when `|Q| = 3`) satisfy the
  hypothesis `hD` of `LonelyNPNS2.exists_offsets` and `LonelyNPNS2.perstate2`: at most `8` elements.
-/
import Mathlib

open Finset

namespace LonelyNPCnf

open scoped Classical

/-- `x` is `1` or `2` modulo every prime of `P`. -/
def Pat (P : Finset ℕ) (x : ℤ) : Prop := ∀ p ∈ P, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]

/-- The primes of `Q` at which `x` is `2`. -/
noncomputable def tset (Q : Finset ℕ) (x : ℤ) : Finset ℕ := Q.filter (fun p => x ≡ 2 [ZMOD p])

lemma same_tset (Q : Finset ℕ) (x x' : ℤ) (hx : Pat Q x) (hx' : Pat Q x')
    (h : tset Q x = tset Q x') : ∀ p ∈ Q, x ≡ x' [ZMOD p] := by
  intro p hp
  by_cases h2 : x ≡ 2 [ZMOD p]
  · have : p ∈ tset Q x := by unfold tset; simp [hp, h2]
    rw [h] at this
    unfold tset at this
    have h2' : x' ≡ 2 [ZMOD p] := (Finset.mem_filter.1 this).2
    exact h2.trans h2'.symm
  · have h1 : x ≡ 1 [ZMOD p] := (hx p hp).resolve_right h2
    have h2' : ¬ x' ≡ 2 [ZMOD p] := by
      intro h2'
      have : p ∈ tset Q x' := by unfold tset; simp [hp, h2']
      rw [← h] at this
      unfold tset at this
      exact h2 (Finset.mem_filter.1 this).2
    have h1' : x' ≡ 1 [ZMOD p] := (hx' p hp).resolve_right h2'
    exact h1.trans h1'.symm

lemma modeq_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (x x' : ℤ)
    (h : ∀ p ∈ Q, x ≡ x' [ZMOD p]) : x ≡ x' [ZMOD (∏ p ∈ Q, p : ℕ)] := by
  rw [Int.modEq_iff_dvd]
  have hd : (∏ p ∈ Q, p) ∣ (x' - x).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hQ p hp).prime) (fun p hp =>
      Int.natCast_dvd.1 (Int.modEq_iff_dvd.1 (h p hp)))
  exact Int.natCast_dvd.2 hd

/-- Representative of a pattern with prescribed set of 2's (or `0` if none exists). -/
noncomputable def rep (P Q : Finset ℕ) (T : Finset ℕ) : ℤ :=
  if h : ∃ x, Pat P x ∧ tset Q x = T then h.choose else 0

lemma rep_spec (P Q : Finset ℕ) (x : ℤ) (hx : Pat P x) :
    Pat P (rep P Q (tset Q x)) ∧ tset Q (rep P Q (tset Q x)) = tset Q x := by
  have h : ∃ x', Pat P x' ∧ tset Q x' = tset Q x := ⟨x, hx, rfl⟩
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

lemma rep_cover (P Q : Finset ℕ) (hQP : Q ⊆ P) (hQ : ∀ p ∈ Q, p.Prime) (x : ℤ) (hx : Pat P x) :
    x ≡ rep P Q (tset Q x) [ZMOD (∏ p ∈ Q, p : ℕ)] := by
  obtain ⟨h1, h2⟩ := rep_spec P Q x hx
  apply modeq_prod Q hQ
  exact same_tset Q x _ (fun p hp => hx p (hQP hp)) (fun p hp => h1 p (hQP hp)) h2.symm

/-- **Alphabet, general residue.**  At most `2^|Q| + 1` residues suffice. -/
theorem alphabet_any (P Q : Finset ℕ) (hQP : Q ⊆ P) (hQ : ∀ p ∈ Q, p.Prime) (r : ℤ) :
    ∃ D : Finset ℤ, D.card ≤ 2 ^ Q.card + 1 ∧ r ∈ D ∧
      ∀ x : ℤ, Pat P x → ∃ d ∈ D, x ≡ d [ZMOD (∏ p ∈ Q, p : ℕ)] := by
  refine ⟨insert r (Q.powerset.image (rep P Q)), ?_, Finset.mem_insert_self _ _, ?_⟩
  · calc (insert r (Q.powerset.image (rep P Q))).card
        ≤ (Q.powerset.image (rep P Q)).card + 1 := Finset.card_insert_le _ _
      _ ≤ Q.powerset.card + 1 := by gcongr; exact Finset.card_image_le
      _ = 2 ^ Q.card + 1 := by rw [Finset.card_powerset]
  · intro x hx
    refine ⟨rep P Q (tset Q x), Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨tset Q x, Finset.mem_powerset.2 (Finset.filter_subset _ _), rfl⟩), ?_⟩
    exact rep_cover P Q hQP hQ x hx

/-- **Alphabet, pattern residue.**  If `r` is itself a pattern residue on `Q`, at most `2^|Q|`
residues suffice. -/
theorem alphabet_pat (P Q : Finset ℕ) (hQP : Q ⊆ P) (hQ : ∀ p ∈ Q, p.Prime) (r : ℤ)
    (hr : Pat Q r) :
    ∃ D : Finset ℤ, D.card ≤ 2 ^ Q.card ∧ r ∈ D ∧
      ∀ x : ℤ, Pat P x → ∃ d ∈ D, x ≡ d [ZMOD (∏ p ∈ Q, p : ℕ)] := by
  have hmem : tset Q r ∈ Q.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  refine ⟨insert r ((Q.powerset.erase (tset Q r)).image (rep P Q)), ?_,
    Finset.mem_insert_self _ _, ?_⟩
  · calc (insert r ((Q.powerset.erase (tset Q r)).image (rep P Q))).card
        ≤ ((Q.powerset.erase (tset Q r)).image (rep P Q)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Q.powerset.erase (tset Q r)).card + 1 := by gcongr; exact Finset.card_image_le
      _ = 2 ^ Q.card := by
        rw [Finset.card_erase_of_mem hmem, Finset.card_powerset]
        have := Nat.one_le_two_pow (n := Q.card)
        omega
  · intro x hx
    by_cases hT : tset Q x = tset Q r
    · refine ⟨r, Finset.mem_insert_self _ _, ?_⟩
      apply modeq_prod Q hQ
      exact same_tset Q x r (fun p hp => hx p (hQP hp)) hr hT
    · refine ⟨rep P Q (tset Q x), Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨tset Q x, Finset.mem_erase.2 ⟨hT, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩,
          rfl⟩), ?_⟩
      exact rep_cover P Q hQP hQ x hx

/-- **The alphabet hypothesis of the per-state reduction.**  Exclusions `(r, q)` with `q` a product
of at most three of the exclusion primes (and `r` a pattern residue when there are three, as for the
clause exclusions) have an alphabet of at most eight residues containing `r` and all pattern
residues. -/
theorem hD_of_shape (P : Finset ℕ) (X : Finset (ℤ × ℕ)) (hPp : ∀ p ∈ P, p.Prime)
    (hshape : ∀ y ∈ X, ∃ Q ⊆ P, y.2 = ∏ p ∈ Q, p ∧ Q.card ≤ 3 ∧
      (Q.card = 3 → ∀ p ∈ Q, y.1 ≡ 1 [ZMOD p] ∨ y.1 ≡ 2 [ZMOD p])) :
    ∀ y ∈ X, ∃ D : Finset ℤ, D.card ≤ 8 ∧ y.1 ∈ D ∧
      ∀ x : ℤ, (∀ p ∈ P, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) → ∃ d ∈ D, x ≡ d [ZMOD y.2] := by
  intro y hy
  obtain ⟨Q, hQP, hq, hc, hr⟩ := hshape y hy
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => hPp p (hQP hp)
  by_cases h3 : Q.card = 3
  · obtain ⟨D, hD, hrD, hcov⟩ := alphabet_pat P Q hQP hQ y.1 (hr h3)
    refine ⟨D, ?_, hrD, ?_⟩
    · rw [h3] at hD; simpa using hD
    · intro x hx
      rw [hq]; exact hcov x hx
  · obtain ⟨D, hD, hrD, hcov⟩ := alphabet_any P Q hQP hQ y.1
    refine ⟨D, ?_, hrD, ?_⟩
    · have : 2 ^ Q.card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · intro x hx
      rw [hq]; exact hcov x hx

end LonelyNPCnf

#print axioms LonelyNPCnf.alphabet_any
#print axioms LonelyNPCnf.alphabet_pat
#print axioms LonelyNPCnf.hD_of_shape
