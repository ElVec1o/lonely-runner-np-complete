/-
# Per-state families: from a 3-CNF formula to a speed set (gap at the CNF level)

CNF-level analogue of `LonelyNPGap2.CNFParams.cnf_gap` for the per-state system of
`LonelyNPNS2` (subsection "Per-state families: exponent 1/2" of Paper A).

From a formula `D : CNFData ν` (distinct primes `π i` for the variables, clauses on distinct
variables) and integers `C`, `h` with

* `4 ≤ C`, `h` prime, `2560 C ≤ h` (that is `40 C M` for `M = 64`),
* every variable prime `π i` satisfies `4 C < π i < h`,
* every clause has at most three literals,

we build the per-state system with `M = 64`, `N = 256 C = 4 C M`, exclusion primes `D.Z`, exclusions
`D.X` (unary `(r, π i)` with `3 ≤ r ≤ π i - 1`, and `(rC, qC)` per clause), obtain its offsets from
`LonelyNPNS2.perstate2` (the alphabet hypothesis is discharged by `LonelyNPCnf.hD_of_shape`), and
show: a satisfiable formula gives a speed set `V` with `ML(V) = 1/64`, an unsatisfiable one a set
with `ML(V) < 1/(64 C)`.

* `cnf_gap2` : the statement for any prime `h ≥ 2560 C` above the variable primes.
* `leastPrime`, `cnf_gap2_least` : the same with `h` the least prime `≥ 2560 C`; Bertrand gives
  `h ≤ 5120 C`, and the only remaining hypothesis on the primes is `4 C < π i < 2560 C`.

Not used: that the `π i` are the first primes above `4 C`, the relation between the number of
variables and `C`, the choice `C = max(4, E^K)`.  Sizes and running times are not formalised.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.LonelyNPGap2
import LRSpectrumFull.LonelyNPNS
import LRSpectrumFull.LonelyNPNS2
import LRSpectrumFull.LonelyNPNS2b
import LRSpectrumFull.LonelyNPNS2c
import LRSpectrumFull.LonelyNPCnf

open Finset LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPGap LonelyNPNS LonelyNPNS2

namespace LonelyNPCnf2

variable {ν : ℕ}

/-- The two kinds of exclusions of a formula. -/
lemma X_cases (D : CNFData ν) (y : ℤ × ℕ) (hy : y ∈ D.X) :
    (∃ (i : Fin ν) (r : ℕ), 3 ≤ r ∧ r ≤ D.π i - 1 ∧ y = ((r : ℤ), D.π i)) ∨
      ∃ Cl ∈ D.Φ, y = ((D.rC Cl : ℤ), D.qC Cl) := by
  unfold CNFData.X at hy
  rcases Finset.mem_union.1 hy with h | h
  · obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
    exact Or.inl ⟨i, r, (Finset.mem_Icc.1 hr).1, (Finset.mem_Icc.1 hr).2, rfl⟩
  · obtain ⟨Cl, hCl, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨Cl, hCl, rfl⟩

lemma rC_pat (D : CNFData ν) (Cl : Clause ν) (i : Fin ν) :
    (D.rC Cl : ℤ) ≡ 1 [ZMOD D.π i] ∨ (D.rC Cl : ℤ) ≡ 2 [ZMOD D.π i] := by
  have h1 : (D.rC Cl : ℤ) ≡ (CNFData.eC Cl i : ℕ) [ZMOD D.π i] :=
    Int.natCast_modEq_iff.2 (D.rC_spec Cl i)
  unfold CNFData.eC at h1
  split_ifs at h1
  · right; simpa using h1
  · left; simpa using h1

/-- Every exclusion of a formula has the shape required by `LonelyNPCnf.hD_of_shape`. -/
lemma shape (D : CNFData ν) (hcl : ∀ Cl ∈ D.Φ, Cl.card ≤ 3) :
    ∀ y ∈ D.X, ∃ Q ⊆ D.Z, y.2 = ∏ p ∈ Q, p ∧ Q.card ≤ 3 ∧
      (Q.card = 3 → ∀ p ∈ Q, y.1 ≡ 1 [ZMOD p] ∨ y.1 ≡ 2 [ZMOD p]) := by
  intro y hy
  rcases X_cases D y hy with ⟨i, r, h3, hr, rfl⟩ | ⟨Cl, hCl, rfl⟩
  · refine ⟨{D.π i}, ?_, by simp, by simp, fun h => ?_⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    · simp at h
  · have hinj : Set.InjOn (fun l : Fin ν × Bool => D.π l.1) (Cl : Set (Fin ν × Bool)) := by
      intro l hl l' hl' h
      exact D.hdist Cl hCl l hl l' hl' (D.hinj h)
    refine ⟨Cl.image (fun l => D.π l.1), ?_, ?_, ?_, fun _ p hp => ?_⟩
    · intro p hp
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_image.2 ⟨l.1, Finset.mem_univ _, rfl⟩
    · show D.qC Cl = _
      unfold CNFData.qC
      rw [Finset.prod_image hinj]
    · rw [Finset.card_image_of_injOn hinj]; exact hcl Cl hCl
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hp
      exact rC_pat D Cl l.1

/-- **The gap reduction from 3-CNF, per-state form.** -/
theorem cnf_gap2 (D : CNFData ν) (C h : ℕ) (hC : 4 ≤ C) (hh : h.Prime) (hhb : 2560 * C ≤ h)
    (hπ : ∀ i, 4 * C < D.π i) (hπh : ∀ i, D.π i < h)
    (hcl : ∀ Cl ∈ D.Φ, Cl.card ≤ 3) :
    ∃ V : Finset ℕ, (Sat D.Φ → GSys.YesInst V 64) ∧ (¬ Sat D.Φ → GSys.NoInst V 64 C) := by
  have hZp : ∀ p ∈ D.Z, ∃ i, p = D.π i := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨i, rfl⟩
  have hPp : ∀ p ∈ D.Z, p.Prime := by
    intro p hp; obtain ⟨i, rfl⟩ := hZp p hp; exact D.hprime i
  have hPZ : ∀ p ∈ D.Z, 4 * C < p := by
    intro p hp; obtain ⟨i, rfl⟩ := hZp p hp; exact hπ i
  have hPh : ∀ p ∈ D.Z, p ≠ h := by
    intro p hp; obtain ⟨i, rfl⟩ := hZp p hp; exact (hπh i).ne
  have hPM : ∀ p ∈ D.Z, ¬ p ∣ 64 := by
    intro p hp hd
    have h2 : p ∣ 2 ^ 6 := by simpa using hd
    have := (Nat.prime_dvd_prime_iff_eq (hPp p hp) Nat.prime_two).1
      ((hPp p hp).dvd_of_dvd_pow h2)
    have := hPZ p hp
    omega
  have hX : ∀ y ∈ D.X, (∃ Q ⊆ D.Z, y.2 = ∏ p ∈ Q, p) ∧ 2 ≤ y.2 ∧ IsCoprime y.1 (y.2 : ℤ) := by
    intro y hy
    obtain ⟨Q, hQ, hq, -, -⟩ := shape D hcl y hy
    refine ⟨⟨Q, hQ, hq⟩, ?_, ?_⟩
    · rcases X_cases D y hy with ⟨i, r, h3, hr, rfl⟩ | ⟨Cl, hCl, rfl⟩
      · have := (D.hprime i).two_le; simpa using this
      · have := D.qC_ge Cl hCl; simpa using (by omega : 2 ≤ D.qC Cl)
    · rcases X_cases D y hy with ⟨i, r, h3, hr, rfl⟩ | ⟨Cl, hCl, rfl⟩
      · show IsCoprime ((r : ℕ) : ℤ) ((D.π i : ℕ) : ℤ)
        rw [Nat.isCoprime_iff_coprime]
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (D.hprime i)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      · show IsCoprime ((D.rC Cl : ℕ) : ℤ) ((D.qC Cl : ℕ) : ℤ)
        rw [Nat.isCoprime_iff_coprime]
        exact D.rC_coprime Cl hCl
  have hunary : ∀ p ∈ D.Z, ∀ r : ℤ, 3 ≤ r → r ≤ p - 1 → (r, p) ∈ D.X := by
    intro p hp r h3 hr
    obtain ⟨i, rfl⟩ := hZp p hp
    unfold CNFData.X
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
    refine Finset.mem_image.2 ⟨r.toNat, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    omega
  obtain ⟨S, h1, h2, h3, h4, h5, h6, hy, hn, -, -⟩ :=
    perstate2 C 64 h (256 * C) D.Z D.X hC (by norm_num) hh (by omega) hPp hPZ hPh hPM hX
      (by omega) hunary (LonelyNPCnf.hD_of_shape D.Z D.X hPp (shape D hcl))
  have hsolve : ∀ x : ℤ, S.Solves x ↔ D.SolvesZX x := by
    intro x
    unfold PSys.Solves CNFData.SolvesZX
    rw [h5, h6]
  refine ⟨S.V, fun hsat => ?_, fun hns => ?_⟩
  · obtain ⟨x, hx⟩ := D.sat_iff_solves.1 hsat
    have := hy ⟨x, (hsolve x).2 hx⟩
    rwa [h2] at this
  · have hno : ¬ ∃ x : ℤ, S.Solves x := by
      rintro ⟨x, hx⟩
      exact hns (D.sat_iff_solves.2 ⟨x, (hsolve x).1 hx⟩)
    have := hn hno
    rwa [h1, h2] at this

/-! ### `h` the least prime `≥ n` -/

open scoped Classical in
/-- The least prime `≥ n`. -/
noncomputable def leastPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

lemma leastPrime_spec (n : ℕ) : n ≤ leastPrime n ∧ (leastPrime n).Prime := by
  classical
  unfold leastPrime
  exact Nat.find_spec (Nat.exists_infinite_primes n)

lemma leastPrime_le (n : ℕ) (hn : n ≠ 0) : leastPrime n ≤ 2 * n := by
  classical
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  have : leastPrime n ≤ p := by
    unfold leastPrime
    exact Nat.find_min' (Nat.exists_infinite_primes n) ⟨hnp.le, hp⟩
  omega

lemma leastPrime_min (n p : ℕ) (hp : p.Prime) (hnp : n ≤ p) : leastPrime n ≤ p := by
  classical
  unfold leastPrime
  exact Nat.find_min' (Nat.exists_infinite_primes n) ⟨hnp, hp⟩

/-- **The gap reduction with the parameters of the paper.**  `h` is the least prime `≥ 2560 C`
(so `h ≤ 5120 C`), `M = 64`; the variable primes lie strictly between `4 C` and `2560 C`. -/
theorem cnf_gap2_least (D : CNFData ν) (C : ℕ) (hC : 4 ≤ C)
    (hπ : ∀ i, 4 * C < D.π i ∧ D.π i < 2560 * C) (hcl : ∀ Cl ∈ D.Φ, Cl.card ≤ 3) :
    leastPrime (2560 * C) ≤ 5120 * C ∧
    ∃ V : Finset ℕ, (Sat D.Φ → GSys.YesInst V 64) ∧ (¬ Sat D.Φ → GSys.NoInst V 64 C) := by
  obtain ⟨h1, h2⟩ := leastPrime_spec (2560 * C)
  refine ⟨by have := leastPrime_le (2560 * C) (by omega); omega, ?_⟩
  exact cnf_gap2 D C _ hC h2 h1 (fun i => (hπ i).1) (fun i => by have := (hπ i).2; omega) hcl

end LonelyNPCnf2

#print axioms LonelyNPCnf2.cnf_gap2
#print axioms LonelyNPCnf2.cnf_gap2_least
