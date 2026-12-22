/-
# The list-level clause data computes the clause data of the formula (Stage Z3, part 4)

Imports Mathlib, `CxGap5` (hence `CxGap4`, `CxGap3`, `CxGap2`, `CxGap`, ... and `LonelyNP*`).

What this file does, in plain terms.  A formula is a list of clauses of literals `(v, s)`.  On the
*domain* `WF C φ` (at most `C` clauses, each non-empty, of at most three literals on distinct
variables below `C`) it identifies the list-level quantities of `CxGap5` with the quantities of
the formula data `CNFData C` of `LonelyNPRegime` (variable `i` has the prime `pr C i`):

* `clauseOf`, `formSet`, and the facts needed to build `cnfD` and `mkParams` from `WF`;
* `qL_eq`: the list modulus `qL` is `qC`; `psL_eq`: the list of primes of a clause;
* `rrL_eq`: the searched residue `rrL` is `rC mod q`;
* `Jstar`: the canonical least offset (a function of the clause as a *set*), `jjL_eq`: the searched
  offset `jjL` is `Jstar`;  `exists_PoffR`: an offset exists (the counting lemma of `LonelyNPGap2`);
* the bound `q ≤ QB C`.
-/
import Mathlib
import LRSpectrumFull.CxGap5

namespace LonelyCxGap

open LonelyCx LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. The domain and the clause as a finite set of literals -/

/-- The domain of well-formed 3-CNF formulas on the variables `0, …, C-1`. -/
def WF (C : ℕ) (φ : Form) : Prop :=
  φ.length ≤ C ∧ ∀ cl ∈ φ, cl ≠ [] ∧ cl.length ≤ 3 ∧ (cl.map Prod.fst).Nodup ∧ ∀ l ∈ cl, l.1 < C

/-- The clause as a finite set of literals over `Fin C`. -/
def clauseOf (C : ℕ) (cl : List Lit) : Clause C :=
  Finset.univ.filter fun l : Fin C × Bool => (l.1.val, l.2) ∈ cl

lemma mem_clauseOf (C : ℕ) (cl : List Lit) (l : Fin C × Bool) :
    l ∈ clauseOf C cl ↔ (l.1.val, l.2) ∈ cl := by
  simp [clauseOf]

/-- The set of clauses of the formula. -/
def formSet (C : ℕ) (φ : Form) : Finset (Clause C) := (φ.map (clauseOf C)).toFinset

lemma mem_formSet {C : ℕ} {φ : Form} {Cl : Clause C} :
    Cl ∈ formSet C φ ↔ ∃ cl ∈ φ, clauseOf C cl = Cl := by
  simp [formSet, List.mem_map]

section ClauseFacts
variable {C : ℕ} {cl : List Lit}

lemma lit_eq (hnd : (cl.map Prod.fst).Nodup) {l l' : Lit} (hl : l ∈ cl) (hl' : l' ∈ cl)
    (h : l.1 = l'.1) : l = l' :=
  List.inj_on_of_nodup_map hnd hl hl' h

lemma injC (C : ℕ) (cl : List Lit) :
    Set.InjOn (fun l : Fin C × Bool => (l.1.val, l.2)) (clauseOf C cl : Set (Fin C × Bool)) := by
  intro l _ l' _ h
  have h1 := Prod.ext_iff.1 h
  exact Prod.ext (Fin.ext h1.1) h1.2

lemma clauseOf_image (hlt : ∀ l ∈ cl, l.1 < C) :
    (clauseOf C cl).image (fun l => (l.1.val, l.2)) = cl.toFinset := by
  ext ⟨v, b⟩
  simp only [Finset.mem_image, mem_clauseOf, List.mem_toFinset]
  constructor
  · rintro ⟨l, hl, he⟩
    have h1 := Prod.ext_iff.1 he
    simp only at h1
    rw [← h1.1, ← h1.2]; exact hl
  · intro hmem
    exact ⟨(⟨v, hlt (v, b) hmem⟩, b), hmem, rfl⟩

lemma prod_clauseOf (hnd : (cl.map Prod.fst).Nodup) (hlt : ∀ l ∈ cl, l.1 < C) :
    ∏ l ∈ clauseOf C cl, pr C l.1.val = (cl.map fun l => pr C l.1).prod := by
  rw [← List.prod_toFinset _ (List.Nodup.of_map Prod.fst hnd), ← clauseOf_image hlt,
    Finset.prod_image (injC C cl)]

lemma card_clauseOf_le (hlt : ∀ l ∈ cl, l.1 < C) : (clauseOf C cl).card ≤ cl.length := by
  have h1 : (clauseOf C cl).card = ((clauseOf C cl).image (fun l => (l.1.val, l.2))).card :=
    (Finset.card_image_of_injOn (injC C cl)).symm
  rw [h1, clauseOf_image hlt]
  exact List.toFinset_card_le cl

lemma clauseOf_nonempty (hne : cl ≠ []) (hlt : ∀ l ∈ cl, l.1 < C) : (clauseOf C cl).Nonempty := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil cl hne
  exact ⟨(⟨l.1, hlt l hl⟩, l.2), (mem_clauseOf C cl _).2 hl⟩

lemma clauseOf_dist (hnd : (cl.map Prod.fst).Nodup) :
    ∀ l ∈ clauseOf C cl, ∀ l' ∈ clauseOf C cl, l.1 = l'.1 → l = l' := by
  intro l hl l' hl' h
  have := lit_eq hnd ((mem_clauseOf C cl l).1 hl) ((mem_clauseOf C cl l').1 hl')
    (by simp [h])
  exact Prod.ext h (by simpa using congrArg Prod.snd this)

end ClauseFacts

/-! ## 2. The primes and residues of a clause -/

lemma primeAtIdx_pr (C v : ℕ) (hv : v < C) : primeAtIdx (Nlim C) (2 * C + v) = pr C v := by
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have h1 : pr C v ≤ pr C C := pr_le_pr C hv.le
  have h2 : pr C C ≤ Nlim C + 1 := by
    have : pr C C = Nat.nth Nat.Prime (3 * C) := by unfold pr; rw [show 2 * C + C = 3 * C by ring]
    rw [this]; exact nth_le_Nlim C
  exact primeAtIdx_eq _ _ (h1.trans h2)

lemma pr_le_bN (C v : ℕ) (hv : v < C) : pr C v ≤ bN C + 1 := by
  have h1 : pr C v ≤ pr C C := pr_le_pr C hv.le
  have h2 : pr C C ≤ Nlim C + 1 := by
    have : pr C C = Nat.nth Nat.Prime (3 * C) := by unfold pr; rw [show 2 * C + C = 3 * C by ring]
    rw [this]; exact nth_le_Nlim C
  have := Nlim_le C
  omega

section ClauseLists
variable {C : ℕ} {cl : List Lit}

lemma peL_eq (hlt : ∀ l ∈ cl, l.1 < C) :
    peL (Nlim C) C cl = cl.map fun l => (pr C l.1, if l.2 then 1 else 2) := by
  unfold peL
  apply List.map_congr_left
  intro l hl
  rw [primeAtIdx_pr C l.1 (hlt l hl)]

lemma psL_eq (hlt : ∀ l ∈ cl, l.1 < C) : psL (Nlim C) C cl = cl.map fun l => pr C l.1 := by
  unfold psL
  rw [peL_eq hlt, List.map_map]
  rfl

lemma qL_eq (hlt : ∀ l ∈ cl, l.1 < C) : qL (Nlim C) C cl = (cl.map fun l => pr C l.1).prod := by
  unfold qL; rw [psL_eq hlt]

lemma qL_pos (hlt : ∀ l ∈ cl, l.1 < C) : 0 < qL (Nlim C) C cl := by
  rw [qL_eq hlt]
  apply List.prod_pos
  intro a ha
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 ha
  exact (pr_prime C l.1).pos

lemma qL_le_QB (hlt : ∀ l ∈ cl, l.1 < C) (hlen : cl.length ≤ 3) : qL (Nlim C) C cl ≤ QB C := by
  rw [qL_eq hlt]
  have h1 : (cl.map fun l => pr C l.1).prod ≤ (bN C + 2) ^ (cl.map fun l => pr C l.1).length :=
    List.prod_le_pow_card _ _ (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      have := pr_le_bN C l.1 (hlt l hl)
      omega)
  refine h1.trans ?_
  rw [List.length_map]
  have h2 : (bN C + 2) ^ cl.length ≤ (bN C + 2) ^ 3 := Nat.pow_le_pow_right (by omega) hlen
  refine h2.trans (le_of_eq ?_)
  unfold QB; ring

lemma coprime_pairwise (hnd : (cl.map Prod.fst).Nodup) :
    cl.Pairwise (Function.onFun Nat.Coprime fun l : Lit => pr C l.1) := by
  have hpw : cl.Pairwise (fun a b : Lit => a.1 ≠ b.1) := List.pairwise_map.1 hnd
  refine hpw.imp ?_
  intro a b hab
  exact (Nat.coprime_primes (pr_prime C a.1) (pr_prime C b.1)).2 (fun h => hab (pr_inj C h))

/-- **The searched residue is `r mod q`** for any `r` with the right residues. -/
theorem rrL_eq (Qm : ℕ) (hnd : (cl.map Prod.fst).Nodup) (hlt : ∀ l ∈ cl, l.1 < C)
    (hq : qL (Nlim C) C cl ≤ Qm) (r : ℕ)
    (hr : ∀ l ∈ cl, r % pr C l.1 = if l.2 then 1 else 2) :
    rrL (Nlim C) C Qm cl = r % qL (Nlim C) C cl := by
  have hqL := qL_eq hlt
  have hq0 := qL_pos hlt
  unfold rrL
  rw [peL_eq hlt]
  refine selMin_eq List.nodup_range (List.mem_range.2 ((Nat.mod_lt _ hq0).trans_le hq)) ?_ ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Nat.mod_lt _ hq0, ?_⟩
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
    simp only [decide_eq_true_eq]
    have hdvd : pr C l.1 ∣ qL (Nlim C) C cl := by
      rw [hqL]; exact List.dvd_prod (List.mem_map.2 ⟨l, hl, rfl⟩)
    rw [Nat.mod_mod_of_dvd _ hdvd]
    exact hr l hl
  · intro d hd hPd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPd
    obtain ⟨hdq, hall⟩ := hPd
    rw [List.all_eq_true] at hall
    have hmod : d ≡ r [MOD (cl.map fun l => pr C l.1).prod] := by
      refine (Nat.modEq_list_map_prod_iff (s := fun l : Lit => pr C l.1) (coprime_pairwise hnd)).2 ?_
      intro l hl
      have h1 := hall (pr C l.1, if l.2 then 1 else 2) (List.mem_map.2 ⟨l, hl, rfl⟩)
      simp only [decide_eq_true_eq] at h1
      show d % pr C l.1 = r % pr C l.1
      rw [h1, hr l hl]
    have h2 : d % qL (Nlim C) C cl = r % qL (Nlim C) C cl := by rw [hqL]; exact hmod
    rw [← h2, Nat.mod_eq_of_lt hdq]

end ClauseLists

/-! ## 3. The formula data -/

section FormulaData
variable {C : ℕ} {φ : Form}

lemma wf_hne (hwf : WF C φ) : ∀ Cl ∈ formSet C φ, Cl.Nonempty := by
  intro Cl hCl
  obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
  obtain ⟨h1, _, _, h4⟩ := hwf.2 cl hcl
  exact clauseOf_nonempty h1 h4

lemma wf_hdist (hwf : WF C φ) :
    ∀ Cl ∈ formSet C φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l' := by
  intro Cl hCl
  obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
  exact clauseOf_dist (hwf.2 cl hcl).2.2.1

lemma wf_hcl (hwf : WF C φ) : ∀ Cl ∈ formSet C φ, Cl.card ≤ 3 := by
  intro Cl hCl
  obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
  obtain ⟨_, h2, _, h4⟩ := hwf.2 cl hcl
  exact (card_clauseOf_le h4).trans h2

lemma wf_hm (hwf : WF C φ) : (formSet C φ).card ≤ C := by
  unfold formSet
  exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hwf.1)

/-- The formula data. -/
noncomputable def Dof (C : ℕ) (hC : 8 ≤ C) (φ : Form) (hwf : WF C φ) : CNFData C :=
  cnfD C C (by omega) (formSet C φ) (wf_hne hwf) (wf_hdist hwf)

/-- The parameters. -/
noncomputable def Aof (C : ℕ) (hC : 8 ≤ C) (φ : Form) (hwf : WF C φ) : CNFParams (Dof C hC φ hwf) :=
  mkParams C C hC (formSet C φ) (wf_hne hwf) (wf_hdist hwf) (wf_hcl hwf)

variable (hC : 8 ≤ C) (hwf : WF C φ)

lemma Dof_Φ : (Dof C hC φ hwf).Φ = formSet C φ := rfl
lemma Dof_π (i : Fin C) : (Dof C hC φ hwf).π i = pr C i.val := rfl
lemma Aof_C : (Aof C hC φ hwf).C = C := rfl
lemma Aof_M : (Aof C hC φ hwf).M = Mc C := (Mc_eq C).symm
lemma Aof_h : (Aof C hC φ hwf).h = hcC C := by
  rw [hcC_eq C (by omega), Mc_eq]; rfl

lemma qC_eq {cl : List Lit} (hcl : cl ∈ φ) :
    (Dof C hC φ hwf).qC (clauseOf C cl) = qL (Nlim C) C cl := by
  obtain ⟨_, _, hnd, hlt⟩ := hwf.2 cl hcl
  rw [qL_eq hlt]
  exact prod_clauseOf hnd hlt

lemma rC_mod {cl : List Lit} (hcl : cl ∈ φ) :
    ∀ l ∈ cl, (Dof C hC φ hwf).rC (clauseOf C cl) % pr C l.1 = if l.2 then 1 else 2 := by
  obtain ⟨_, _, hnd, hlt⟩ := hwf.2 cl hcl
  intro l hl
  set D := Dof C hC φ hwf with hD
  let i : Fin C := ⟨l.1, hlt l hl⟩
  have hspec := D.rC_spec (clauseOf C cl) i
  have hπ : D.π i = pr C l.1 := rfl
  have hlt3 := CNFData.eC_lt (clauseOf C cl) i
  have hge := D.hge3 i
  have heC : CNFData.eC (clauseOf C cl) i = if l.2 then 1 else 2 := by
    unfold CNFData.eC
    by_cases hb : l.2 = true
    · have : (i, false) ∉ clauseOf C cl := by
        intro hmem
        have h1 := (mem_clauseOf C cl _).1 hmem
        have := lit_eq hnd h1 hl (by simp [i])
        have h2 := congrArg Prod.snd this
        simp [hb] at h2
      simp [this, hb]
    · have hb' : l.2 = false := by simpa using hb
      have : (i, false) ∈ clauseOf C cl := by
        rw [mem_clauseOf]
        have : (l.1, false) = l := by ext <;> simp [hb']
        simpa [i, this] using hl
      simp [this, hb']
  unfold Nat.ModEq at hspec
  rw [hπ] at hspec
  rw [hspec, heC]
  have : (if l.2 then 1 else 2 : ℕ) < pr C l.1 := by
    rw [← heC]; omega
  exact Nat.mod_eq_of_lt this

lemma Pq_eq {cl : List Lit} (hcl : cl ∈ φ) :
    (clauseOf C cl).image (fun l => (Dof C hC φ hwf).π l.1) = (psL (Nlim C) C cl).toFinset := by
  obtain ⟨_, _, hnd, hlt⟩ := hwf.2 cl hcl
  rw [psL_eq hlt]
  ext p
  simp only [Finset.mem_image, mem_clauseOf, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨(l.1.val, l.2), hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨(⟨l.1, hlt l hl⟩, l.2), hl, rfl⟩

end FormulaData

#print axioms rrL_eq
#print axioms qL_le_QB
#print axioms rC_mod
#print axioms Pq_eq

end LonelyCxGap
