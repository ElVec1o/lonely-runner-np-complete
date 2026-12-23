/-
# Karp track K2: soundness of the tableau instance, part 1 (decoding, per-family extraction, step invariant); part of the proof of `lonely_np_complete` (NPComplete.lean)

Part 1 of the proof of `ClSoundStmt` (`CLInst.lean`): decoding of the witness region, one extraction lemma per constraint
family (a satisfying assignment `f` of `tabInst` gives the semantic fact of the family), the invariant "the assignment at time
`t` is the coded configuration `stepT^[t] c₀`", and the induction step.  Part 2 (`CLSound2.lean`): the initial configuration, the
final configuration and the theorem.  Plan: one extraction lemma per constraint family, then the induction on time.
-/
import LRSpectrumFull.CLInst

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LonelyCx

open Turing Turing.TM2 LonelyCx.TM2P

/-! ## 1. Decoding the witness region `bits* N blank*` -/

theorem witRegion_decode {x0 x1 xN : ℕ} (h01 : x0 ≠ x1) (h0N : x0 ≠ xN) (h1N : x1 ≠ xN)
    (h00 : x0 ≠ 0) (h10 : x1 ≠ 0) (hN0 : xN ≠ 0) :
    ∀ (B : ℕ) (r : ℕ → ℕ), (r 0 = x0 ∨ r 0 = x1 ∨ r 0 = xN) →
      (∀ j < B, [r j, r (j + 1)] ∈
        ([[x0, x0], [x0, x1], [x1, x0], [x1, x1], [x1, xN], [xN, 0], [0, 0]] : List (List ℕ))) →
      (r B = xN ∨ r B = 0) →
      ∃ w : ℕ, Nat.size w ≤ B ∧
        ∀ j ≤ B, r j = (((w.bits.map fun b => if b then x1 else x0) ++ [xN]).getD j 0) := by
  have hne : x0 ≠ x1 ∧ x1 ≠ x0 ∧ x0 ≠ xN ∧ xN ≠ x0 ∧ x1 ≠ xN ∧ xN ≠ x1 ∧ x0 ≠ 0 ∧ 0 ≠ x0 ∧
      x1 ≠ 0 ∧ 0 ≠ x1 ∧ xN ≠ 0 ∧ 0 ≠ xN :=
    ⟨h01, h01.symm, h0N, h0N.symm, h1N, h1N.symm, h00, h00.symm, h10, h10.symm, hN0, hN0.symm⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hne
  intro B
  induction B with
  | zero =>
    intro r h0 _ hB
    have : r 0 = xN := by
      rcases h0 with h | h | h <;> rcases hB with h' | h' <;> simp_all
    refine ⟨0, by simp, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this; simp [*]
  | succ B ih =>
    intro r h0 hp hB
    have key : ∀ b : Bool, r 0 = (if b then x1 else x0) → ∃ w : ℕ, Nat.size w ≤ B + 1 ∧
        ∀ j ≤ B + 1, r j = (((w.bits.map fun b => if b then x1 else x0) ++ [xN]).getD j 0) := by
      intro b hb
      have hr1 : r 1 = x0 ∨ r 1 = x1 ∨ (b = true ∧ r 1 = xN) := by
        have := hp 0 (by omega)
        cases b <;> simp_all
      obtain ⟨w', hw', hr'⟩ := ih (fun j => r (j + 1)) (by rcases hr1 with h | h | h; exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h.2)])
        (fun j hj => hp (j + 1) (by omega)) hB
      have hvalid : w' = 0 → b = true := by
        intro hw0
        subst hw0
        have := hr' 0 (by omega)
        simp at this
        rcases hr1 with h | h | h
        · exact absurd (h.symm.trans this) n3
        · exact absurd (h.symm.trans this) n5
        · exact h.1
      refine ⟨Nat.bit b w', ?_, ?_⟩
      · rw [Nat.size_bit (Nat.bit_ne_zero_iff.2 hvalid)]; omega
      · intro j hj
        rw [Nat.bits_append_bit w' b hvalid]
        cases j with
        | zero => simp [hb]
        | succ j => simpa using hr' j (by omega)
    rcases h0 with h | h | h
    · exact key false (by simp [h])
    · exact key true (by simp [h])
    · refine ⟨0, by simp, fun j hj => ?_⟩
      have hz : ∀ j, j ≤ B + 1 → (j = 0 ∧ r 0 = xN) ∨ r j = 0 := by
        intro j
        induction j with
        | zero => intro _; exact Or.inl ⟨rfl, h⟩
        | succ j ihj =>
          intro hj'
          right
          have := hp j (by omega)
          rcases ihj (by omega) with ⟨rfl, h2⟩ | h2
          · simp [h2, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] at this; exact this
          · simp [h2, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] at this; exact this
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [h]
      · rcases hz j hj with ⟨h1, _⟩ | h3
        · omega
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          simp [h3]

/-! ## 2. Extraction lemmas: a satisfying assignment satisfies each family -/

section Sound

variable {A : TM2ComputableAux Sym Sym} [DecidableEq A.tm.Λ] [DecidableEq A.tm.σ] {C : Codes A}

/-- `f` satisfies every constraint of the tableau instance. -/
abbrev Sat (C : Codes A) (ac : List ℕ) (B m : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ c ∈ tabInst C ac B m, c.1.map f ∈ c.2

variable {ac : List ℕ} {B m : ℕ} {f : ℕ → ℕ}

theorem mem_Z {c} (h : c ∈ C.famZ) : c ∈ tabInst C ac B m := by simp only [tabInst, List.mem_append]; tauto
theorem mem_init {c} (h : c ∈ C.famInitView) : c ∈ tabInst C ac B m := by simp only [tabInst, List.mem_append]; tauto
theorem mem_input {c} (h : c ∈ C.famInput ac) : c ∈ tabInst C ac B m := by simp only [tabInst, List.mem_append]; tauto
theorem mem_wit {c} (h : c ∈ C.famWit ac.length B) : c ∈ tabInst C ac B m := by simp only [tabInst, List.mem_append]; tauto
theorem mem_blank {c} (h : c ∈ C.famBlank (hgt A ac.length B m) ac.length B) : c ∈ tabInst C ac B m := by
  simp only [tabInst, List.mem_append]; tauto
theorem mem_view {c} (h : c ∈ C.famView (hgt A ac.length B m) m) : c ∈ tabInst C ac B m := by
  simp only [tabInst, List.mem_append]; tauto
theorem mem_ctl {c} (h : c ∈ C.famCtl m) : c ∈ tabInst C ac B m := by simp only [tabInst, List.mem_append]; tauto
theorem mem_step {c} (h : c ∈ C.famStep (hgt A ac.length B m) m) : c ∈ tabInst C ac B m := by
  simp only [tabInst, List.mem_append]; tauto
theorem mem_final {c} (h : c ∈ C.famFinal (hgt A ac.length B m) m) : c ∈ tabInst C ac B m := by
  simp only [tabInst, List.mem_append]; tauto

theorem sat_Z (hf : Sat C ac B m f) : f zvar = 0 := by
  have := hf _ (mem_Z (List.mem_singleton_self _))
  simpa using this

theorem sat_initView (hf : Sat C ac B m f) :
    ∃ u : V A, u.l = some A.tm.main ∧ u.var = A.tm.initialState ∧ C.ucode u = f (uvar 0) := by
  have := hf _ (mem_init (List.mem_singleton_self _))
  simp [Codes.famInitView] at this
  obtain ⟨u, ⟨-, h1, h2⟩, h3⟩ := this
  exact ⟨u, h1, h2, h3⟩

theorem sat_viewC (hC : C.Good) (hf : Sat C ac B m f) {t : ℕ} (ht : t ≤ m) (k : A.tm.K) {i : ℕ}
    (hi : i < dA A) :
    ∃ u : V A, C.ucode u = f (uvar t) ∧
      C.ccode k ((u.win k).1[i]?) = f (cref (hgt A ac.length B m) t (C.kidx k) i) := by
  have := hf ([uvar t, cref (hgt A ac.length B m) t (C.kidx k) i], C.viewTab k i)
    (mem_view (by
      simp only [Codes.famView, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨t, by omega, k, hC.ks_all k, i, hi, rfl⟩))
  simp only [Codes.viewTab, List.mem_map, List.map_cons, List.map_nil] at this
  obtain ⟨u, -, hu⟩ := this
  simp at hu
  exact ⟨u, hu.1, hu.2⟩

theorem sat_ctl (hf : Sat C ac B m f) {t : ℕ} (ht : t < m) :
    ∃ u u' : V A, C.ucode u = f (uvar t) ∧ C.ucode u' = f (uvar (t + 1)) ∧
      u'.l = (localStep A.tm.m u).l ∧ u'.var = (localStep A.tm.m u).var := by
  have := hf ([uvar t, uvar (t + 1)], C.ctlTab)
    (mem_ctl (by simp only [Codes.famCtl, List.mem_map, List.mem_range]; exact ⟨t, ht, rfl⟩))
  simp [Codes.ctlTab] at this
  obtain ⟨u, -, u', ⟨-, h1, h2⟩, h3, h4⟩ := this
  exact ⟨u, u', h3, h4, h1, h2⟩

theorem sat_step (hC : C.Good) (hf : Sat C ac B m f) {t : ℕ} (ht : t < m) (k : A.tm.K) {i' : ℕ}
    (hi : i' < hgt A ac.length B m) :
    ∃ (u : V A) (xs : List (Option (A.tm.Γ k))), C.ucode u = f (uvar t) ∧
      xs.map (C.ccode k) = (List.range (2 * dA A + 1)).map
        (fun q => f (cref (hgt A ac.length B m) t (C.kidx k) (i' - dA A + q))) ∧
      f (cvar (t + 1) (C.kidx k) i') = C.ccode k (stepVal A.tm.m u k (min i' (2 * dA A)) xs) := by
  have hm : ((uvar t :: ((List.range (2 * dA A + 1)).map fun q =>
      cref (hgt A ac.length B m) t (C.kidx k) (i' - dA A + q))) ++ [cvar (t + 1) (C.kidx k) i'],
      ((List.range (2 * dA A + 1)).map (C.stepTab k)).getD (min i' (2 * dA A)) []) ∈
      C.famStep (hgt A ac.length B m) m := by
    simp only [Codes.famStep, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨k, hC.ks_all k, t, ht, i', hi, rfl⟩
  have := hf _ (mem_step hm)
  rw [Codes.tabs_getD] at this
  simp only [Codes.stepTab, List.mem_flatMap, List.mem_map, mem_listsOfLen] at this
  obtain ⟨u, -, xs, ⟨hl, -⟩, he⟩ := this
  simp only [List.map_append, List.map_cons, List.map_map, List.map_nil, List.cons_append,
    List.cons.injEq] at he
  obtain ⟨h1, h2⟩ := he
  obtain ⟨h3, h4⟩ := List.append_inj' h2 rfl
  simp only [List.cons.injEq, and_true] at h4
  exact ⟨u, xs, h1, h3, h4.symm⟩

theorem sat_input0 (hf : Sat C ac B m f) : f (cvar 0 (C.kidx A.tm.k₀) 0) = C.inC 0 := by
  have := hf ([cvar 0 (C.kidx A.tm.k₀) 0], [[C.inC 0]])
    (mem_input (by simp only [Codes.famInput, List.mem_cons, true_or]))
  simpa using this

theorem sat_inputI (hf : Sat C ac B m f) {i : ℕ} (hi : i < ac.length) :
    f (cvar 0 (C.kidx A.tm.k₀) (i + 1)) = C.inC (ac.getD i 0) := by
  have := hf ([cvar 0 (C.kidx A.tm.k₀) (i + 1)], [[C.inC (ac.getD i 0)]])
    (mem_input (by
      simp only [Codes.famInput, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩))
  simpa using this

theorem sat_wit0 (hf : Sat C ac B m f) :
    f (cvar 0 (C.kidx A.tm.k₀) (ac.length + 1)) = C.inC 2 ∨
      f (cvar 0 (C.kidx A.tm.k₀) (ac.length + 1)) = C.inC 3 ∨
      f (cvar 0 (C.kidx A.tm.k₀) (ac.length + 1)) = C.inC 1 := by
  have := hf ([cvar 0 (C.kidx A.tm.k₀) (ac.length + 1)], [[C.inC 2], [C.inC 3], [C.inC 1]])
    (mem_wit (by simp only [Codes.famWit, List.mem_append, List.mem_cons, true_or, or_true]))
  simpa using this

theorem sat_witPair (hf : Sat C ac B m f) {j : ℕ} (hj : j < B) :
    [f (cvar 0 (C.kidx A.tm.k₀) (ac.length + 1 + j)),
      f (cvar 0 (C.kidx A.tm.k₀) (ac.length + 2 + j))] ∈ C.pairTab := by
  have := hf ([cvar 0 (C.kidx A.tm.k₀) (ac.length + 1 + j), cvar 0 (C.kidx A.tm.k₀) (ac.length + 2 + j)],
      C.pairTab)
    (mem_wit (by
      simp only [Codes.famWit, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨j, hj, rfl⟩)))
  simpa using this

theorem sat_witLast (hf : Sat C ac B m f) :
    f (cvar 0 (C.kidx A.tm.k₀) (ac.length + 1 + B)) = C.inC 1 ∨
      f (cvar 0 (C.kidx A.tm.k₀) (ac.length + 1 + B)) = 0 := by
  have := hf ([cvar 0 (C.kidx A.tm.k₀) (ac.length + 1 + B)], [[C.inC 1], [0]])
    (mem_wit (by simp [Codes.famWit]))
  simpa using this

theorem sat_blank (hC : C.Good) (hf : Sat C ac B m f) (k : A.tm.K) {i : ℕ} (hi : i < hgt A ac.length B m)
    (h : k ≠ A.tm.k₀ ∨ ac.length + B + 2 ≤ i) : f (cvar 0 (C.kidx k) i) = 0 := by
  have := hf ([cvar 0 (C.kidx k) i], [[0]])
    (mem_blank (by
      simp only [Codes.famBlank, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      exact ⟨k, hC.ks_all k, i, ⟨hi, h⟩, rfl⟩))
  simpa using this

theorem sat_finalView (hf : Sat C ac B m f) :
    ∃ u : V A, u.l = none ∧ u.var = A.tm.initialState ∧ C.ucode u = f (uvar m) := by
  have := hf _ (mem_final (c := ([uvar m], (C.views.filter fun u =>
    decide (u.l = none ∧ u.var = A.tm.initialState)).map fun u => [C.ucode u]))
    (by simp only [Codes.famFinal, List.mem_cons, true_or]))
  simp at this
  obtain ⟨u, ⟨-, h1, h2⟩, h3⟩ := this
  exact ⟨u, h1, h2, h3⟩

theorem sat_finalOut (hC : C.Good) (hf : Sat C ac B m f) :
    f (cref (hgt A ac.length B m) m (C.kidx A.tm.k₁) 0) = C.outC .b1 ∧
    f (cref (hgt A ac.length B m) m (C.kidx A.tm.k₁) 1) = C.outC .N ∧
    f (cref (hgt A ac.length B m) m (C.kidx A.tm.k₁) 2) = 0 := by
  have hk := hC.ks_all A.tm.k₁
  refine ⟨?_, ?_, ?_⟩
  · have := hf ([cref (hgt A ac.length B m) m (C.kidx A.tm.k₁) 0], [[C.outC .b1]])
      (mem_final (by simp only [Codes.famFinal, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨A.tm.k₁, hk, by simp⟩))
    simpa using this
  · have := hf ([cref (hgt A ac.length B m) m (C.kidx A.tm.k₁) 1], [[C.outC .N]])
      (mem_final (by simp only [Codes.famFinal, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨A.tm.k₁, hk, by simp⟩))
    simpa using this
  · have := hf ([cref (hgt A ac.length B m) m (C.kidx A.tm.k₁) 2], [[0]])
      (mem_final (by simp only [Codes.famFinal, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨A.tm.k₁, hk, by simp⟩))
    simpa using this

theorem sat_finalOther (hC : C.Good) (hf : Sat C ac B m f) {k : A.tm.K} (hk1 : k ≠ A.tm.k₁) :
    f (cref (hgt A ac.length B m) m (C.kidx k) 0) = 0 := by
  have := hf ([cref (hgt A ac.length B m) m (C.kidx k) 0], [[0]])
    (mem_final (by
      simp only [Codes.famFinal, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨k, hC.ks_all k, by simp [hk1]⟩))
  simpa using this

/-! ## 3. The invariant and the induction step -/

/-- At time `t` the assignment is the coded configuration `c`, and every stack of `c` has height at most `h0 + t*d`. -/
structure Inv (C : Codes A) (H h0 : ℕ) (f : ℕ → ℕ) (t : ℕ) (c : A.tm.Cfg) : Prop where
  hc : ∀ k j, f (cref H t (C.kidx k) j) = C.ccode k (cell c.stk k j)
  hv : f (uvar t) = C.ucode (view (dA A) c)
  hh : ∀ k, (c.stk k).length ≤ h0 + t * dA A

/-- A view pinned by label, state and the cells of the time-`t` layer is the view of the configuration. -/
theorem pin_view (hC : C.Good) (hf : Sat C ac B m f) {t : ℕ} (ht : t ≤ m) {c : A.tm.Cfg}
    (hcells : ∀ k j, f (cref (hgt A ac.length B m) t (C.kidx k) j) = C.ccode k (cell c.stk k j))
    {u : V A} (hu : C.ucode u = f (uvar t)) (hl : u.l = c.l) (hv : u.var = c.var) :
    f (uvar t) = C.ucode (view (dA A) c) := by
  have : u = view (dA A) c := view_eq_of_cells _ c u hl hv fun k i hi => by
    obtain ⟨u', h1, h2⟩ := sat_viewC hC hf ht k hi
    have : u' = u := hC.ucode_inj (h1.trans hu.symm)
    subst this
    exact hC.ccode_inj k (h2.trans (hcells k i))
  rw [← hu, this]

/-- THE INDUCTION STEP: the assignment at time `t+1` is the coded configuration `stepT c`. -/
theorem step_inv (hC : C.Good) (hf : Sat C ac B m f) {t : ℕ} (ht : t < m) {h0 : ℕ}
    (hh0 : h0 + m * dA A ≤ hgt A ac.length B m) {c : A.tm.Cfg}
    (hI : Inv C (hgt A ac.length B m) h0 f t c) :
    Inv C (hgt A ac.length B m) h0 f (t + 1) (stepT A.tm.m c) := by
  have hhn : ∀ k, ((stepT A.tm.m c).stk k).length ≤ h0 + (t + 1) * dA A := fun k => by
    have h1 : ((stepT A.tm.m c).stk k).length ≤ (c.stk k).length + dA A := height_step_depthOf A.tm.m c k
    have h2 := hI.hh k
    rw [Nat.succ_mul]; omega
  have hmul : (t + 1) * dA A ≤ m * dA A := Nat.mul_le_mul_right _ ht
  have hcells : ∀ k j, f (cref (hgt A ac.length B m) (t + 1) (C.kidx k) j) =
      C.ccode k (cell (stepT A.tm.m c).stk k j) := by
    intro k j
    by_cases hj : j < hgt A ac.length B m
    · have e : cref (hgt A ac.length B m) (t + 1) (C.kidx k) j = cvar (t + 1) (C.kidx k) j := if_pos hj
      rw [e]
      obtain ⟨u, xs, h1, h2, h3⟩ := sat_step hC hf ht k hj
      have hu : u = view (dA A) c := hC.ucode_inj (h1.trans hI.hv)
      subst hu
      have hxs : xs = (List.range (2 * dA A + 1)).map fun q => cell c.stk k (j - dA A + q) := by
        apply List.map_injective_iff.2 (hC.ccode_inj k)
        rw [h2, List.map_map]
        apply List.map_congr_left
        intro q _
        exact hI.hc k _
      rw [h3, hxs, stepVal_window A.tm.m _ c.stk k j (nlen_le _ _ (depth_le_depthOf A.tm.m) k),
        cell_step_depthOf]
    · have e : cref (hgt A ac.length B m) (t + 1) (C.kidx k) j = zvar := if_neg hj
      have hn : cell (stepT A.tm.m c).stk k j = none := by
        have := hhn k
        exact List.getElem?_eq_none (by omega)
      rw [e, hn, hC.ccode_none]
      exact sat_Z hf
  refine ⟨hcells, ?_, hhn⟩
  obtain ⟨u, u', h1, h2, h3, h4⟩ := sat_ctl hf ht
  have hu : u = view (dA A) c := hC.ucode_inj (h1.trans hI.hv)
  subst hu
  exact pin_view hC hf (by omega) hcells h2
    (h3.trans (stepT_l _ _ (depth_le_depthOf A.tm.m) c).symm)
    (h4.trans (stepT_var _ _ (depth_le_depthOf A.tm.m) c).symm)

/-- Iterating the step: for every `t ≤ m`, the assignment codes `stepT^[t] c₀`. -/
theorem iter_inv (hC : C.Good) (hf : Sat C ac B m f) {h0 : ℕ} (hh0 : h0 + m * dA A ≤ hgt A ac.length B m)
    {c0 : A.tm.Cfg} (hI : Inv C (hgt A ac.length B m) h0 f 0 c0) :
    ∀ t ≤ m, Inv C (hgt A ac.length B m) h0 f t ((stepT A.tm.m)^[t] c0) := by
  intro t
  induction t with
  | zero => intro _; exact hI
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply']
    exact step_inv hC hf (by omega) hh0 (ih (by omega))

end Sound

end LonelyCx

#print axioms LonelyCx.witRegion_decode
#print axioms LonelyCx.sat_step
#print axioms LonelyCx.step_inv
#print axioms LonelyCx.iter_inv
