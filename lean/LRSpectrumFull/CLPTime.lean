/-
# Karp track K2: the tableau generator is polynomial time (`ptime_tabInst`, `ptime_instOf`) and `inst_iff` (`a ∈ L ↔ instOf a ∈ TCSP`); part of the proof of `lonely_np_complete` (NPComplete.lean)

`ptime_tabInst`: for ANY `A`, ANY `C : Codes A` (no `Good` needed: all tables of `C` enter as constants) and any `PTime` data
`ac B m : X → _` with `B`, `m` polynomially bounded, `x ↦ tabInst C (ac x) (B x) (m x)` is `PTime`.
`ptime_instOf`: the instance of the reduction `a ↦ tabInst C (serCodes a) ((psize a + c)^c) (T.time.eval (2 + |serCodes a| + (psize a + c)^c))`.
`inst_iff`: `a ∈ L ↔ instOf a ∈ TCSP` from `clSound` and `clComplete` (with `ser_length_witness` and monotonicity of the time polynomial).
-/
import LRSpectrumFull.CLSound2
import LRSpectrumFull.CLComplete2
import LRSpectrumFull.CLDefs
import LRSpectrumFull.CxLib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LonelyCx

open Turing Turing.TM2 LonelyCx.TM2P

/-! ## 1. Combinators: constant lists, constant tables, appends -/

section Comb
variable {X : Type} [Enc X] {κ γ β : Type} [Enc γ] [Enc β]

theorem PTime.constFlatMap (l : List κ) (f : κ → X → List γ) (hf : ∀ k, PTime (f k)) :
    PTime fun x => l.flatMap fun k => f k x := by
  induction l with
  | nil => exact (PTime.const' ([] : List γ)).of_eq fun _ => rfl
  | cons k l ih =>
    exact (PTime.list_append.comp' ((hf k).pair' ih)).of_eq fun x => by simp [List.flatMap_cons]

theorem PTime.constMap (l : List κ) (f : κ → X → γ) (hf : ∀ k, PTime (f k)) :
    PTime fun x => l.map fun k => f k x := by
  induction l with
  | nil => exact (PTime.const' ([] : List γ)).of_eq fun _ => rfl
  | cons k l ih => exact (PTime.cons'.comp' ((hf k).pair' ih)).of_eq fun x => by simp

theorem PTime.append' {f g : X → List γ} (hf : PTime f) (hg : PTime g) : PTime fun x => f x ++ g x :=
  PTime.list_append.comp' (hf.pair' hg)

theorem ptime_constGetD (L : List β) (d : β) : PTime fun n : ℕ => L.getD n d := by
  induction L with
  | nil => exact (PTime.const' d).of_eq fun n => by simp
  | cons a L ih =>
    have h := PTime.ite' (c := fun n : ℕ => decide (n = 0)) (f := fun _ => a)
      (g := fun n => L.getD (n - 1) d) ((PTime.id' (α := ℕ)).beq' (PTime.const' 0)) (PTime.const' a)
      (ih.comp' ((PTime.id' (α := ℕ)).sub' (PTime.const' 1)))
    refine h.of_eq fun n => ?_
    cases n <;> simp

end Comb

/-! ## 2. Polynomials: evaluation is `PTime`, polynomially bounded, monotone -/

theorem ptime_polyEval (p : Polynomial ℕ) : PTime fun n : ℕ => p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add' hq).of_eq fun n => by simp [Polynomial.eval_add]
  | monomial k a =>
    exact ((PTime.const' a).mul' (PTime.nat_pow_bdd (PTime.id' (α := ℕ)) (PTime.const' k)
      (PolyBdd.const k))).of_eq fun n => by simp [Polynomial.eval_monomial]

theorem polyBdd_powk {X : Type} {sz : X → ℕ} {f : X → ℕ} (hf : PolyBdd sz f) (k : ℕ) :
    PolyBdd sz fun x => f x ^ k := by
  induction k with
  | zero => exact (PolyBdd.const 1).of_le fun x => by simp
  | succ k ih => exact PolyBdd.of_le (fun x => by rw [pow_succ]) (ih.mul hf)

theorem polyBdd_polyEval (p : Polynomial ℕ) {X : Type} {sz : X → ℕ} {n : X → ℕ} (hn : PolyBdd sz n) :
    PolyBdd sz fun x => p.eval (n x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact PolyBdd.of_le (fun x => by simp [Polynomial.eval_add]) (hp.add hq)
  | monomial k a =>
    exact PolyBdd.of_le (fun x => by simp [Polynomial.eval_monomial]) ((PolyBdd.const a).mul (polyBdd_powk hn k))

theorem polyEval_mono (p : Polynomial ℕ) : Monotone fun n : ℕ => p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => intro a b h; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hp h) (hq h)
  | monomial k a =>
    intro x y h; simp only [Polynomial.eval_monomial]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

/-! ## 3. Variable numbering is `PTime` -/

section Num
variable {Z : Type} [Enc Z]

theorem ptime_cvar {t k i : Z → ℕ} (ht : PTime t) (hk : PTime k) (hi : PTime i) :
    PTime fun z => cvar (t z) (k z) (i z) :=
  ((PTime.const' 3).mul' (ptime_pair.comp' (ht.pair' (ptime_pair.comp' (hk.pair' hi))))).of_eq fun _ => rfl

theorem ptime_uvar {t : Z → ℕ} (ht : PTime t) : PTime fun z => uvar (t z) :=
  (((PTime.const' 3).mul' ht).add' (PTime.const' 1)).of_eq fun _ => rfl

theorem ptime_cref {H t k j : Z → ℕ} (hH : PTime H) (ht : PTime t) (hk : PTime k) (hj : PTime j) :
    PTime fun z => cref (H z) (t z) (k z) (j z) :=
  (PTime.ite' (c := fun z => decide (j z + 1 ≤ H z)) ((hj.add' (PTime.const' 1)).ble' hH)
    (ptime_cvar ht hk hj) (PTime.const' zvar)).of_eq fun z => by
    unfold cref
    by_cases h : j z < H z
    · have h' : j z + 1 ≤ H z := h
      simp [h, h']
    · have h' : ¬ (j z + 1 ≤ H z) := h
      simp [h, h']

end Num

/-! ## 4. The length lemma and the time bound -/

theorem ser_length_witness {α : Type} [Enc α] (a : α) (w B : ℕ) (h : Nat.size w ≤ B) :
    (ser (enc (a, w))).length ≤ 2 + (serCodes a).length + B := by
  rw [ser_length, serCodes, List.length_map, ser_length]
  simp only [enc_prod, enc_nat, D.size]
  omega

theorem length_le_psize' {α : Type} [Enc α] (l : List α) : l.length ≤ psize l := by
  have := D.length_toList_le (enc l)
  rwa [toList_enc, List.length_map] at this

/-! ## 5. The families -/

section Fam
variable {A : TM2ComputableAux Sym Sym} [DecidableEq A.tm.Λ] [DecidableEq A.tm.σ] (C : Codes A)
variable {X : Type} [Enc X]

theorem ptime_famInput : PTime fun ac : List ℕ => C.famInput ac := by
  have hcv : ∀ {Z : Type} [Enc Z] {i : Z → ℕ}, PTime i →
      PTime fun z => cvar 0 (C.kidx A.tm.k₀) (i z) := fun hi =>
    ptime_cvar (PTime.const' 0) (PTime.const' _) hi
  have hf : PTime fun p : ℕ × ℕ => ([cvar 0 (C.kidx A.tm.k₀) (p.1 + 1)], [[C.inC p.2]]) :=
    (PTime.singleton.comp' (hcv (PTime.fst'.add' (PTime.const' 1)))).pair'
      (PTime.singleton.comp' (PTime.singleton.comp' ((ptime_constGetD C.inCodes 0).comp' PTime.snd')))
  have h2 := (PTime.list_map1 hf).comp' (PTime.list_enum (α := ℕ))
  have h3 := PTime.cons'.comp' ((PTime.const' (([cvar 0 (C.kidx A.tm.k₀) 0], [[C.inC 0]]) :
      List ℕ × List (List ℕ))).pair' h2)
  refine h3.of_eq fun ac => ?_
  simp only [Codes.famInput]
  rw [zip_range_eq, List.map_map]
  rfl

theorem ptime_famWit {s B : X → ℕ} (hs : PTime s) (hB : PTime B) (hBb : PolyBdd psize B) :
    PTime fun x => C.famWit (s x) (B x) := by
  have hcv : ∀ {Z : Type} [Enc Z] {i : Z → ℕ}, PTime i →
      PTime fun z => cvar 0 (C.kidx A.tm.k₀) (i z) := fun hi =>
    ptime_cvar (PTime.const' 0) (PTime.const' _) hi
  have hs' : PTime fun y : X × ℕ => s y.1 := hs.comp' PTime.fst'
  have h1 : PTime fun x => ([cvar 0 (C.kidx A.tm.k₀) (s x + 1)], [[C.inC 2], [C.inC 3], [C.inC 1]]) :=
    (PTime.singleton.comp' (hcv (hs.add' (PTime.const' 1)))).pair' (PTime.const' _)
  have hel : PTime fun y : X × ℕ =>
      ([cvar 0 (C.kidx A.tm.k₀) (s y.1 + 1 + y.2), cvar 0 (C.kidx A.tm.k₀) (s y.1 + 2 + y.2)], C.pairTab) :=
    (PTime.cons'.comp' ((hcv ((hs'.add' (PTime.const' 1)).add' PTime.snd')).pair'
      (PTime.singleton.comp' (hcv ((hs'.add' (PTime.const' 2)).add' PTime.snd'))))).pair' (PTime.const' _)
  have h2 := PTime.map' hel (PTime.list_range hB hBb)
  have h3 : PTime fun x => ([cvar 0 (C.kidx A.tm.k₀) (s x + 1 + B x)], [[C.inC 1], [0]]) :=
    (PTime.singleton.comp' (hcv ((hs.add' (PTime.const' 1)).add' hB))).pair' (PTime.const' _)
  exact (PTime.append' (PTime.cons'.comp' (h1.pair' h2)) (PTime.singleton.comp' h3)).of_eq fun x => rfl

theorem ptime_famBlank {H s B : X → ℕ} (hH : PTime H) (hHb : PolyBdd psize H) (hs : PTime s) (hB : PTime B) :
    PTime fun x => C.famBlank (H x) (s x) (B x) := by
  refine (PTime.constFlatMap C.ks (fun k x => (((List.range (H x)).filter fun i =>
      decide (k ≠ A.tm.k₀ ∨ s x + B x + 2 ≤ i)).map fun i => ([cvar 0 (C.kidx k) i], [[0]])))
      (fun k => ?_)).of_eq fun x => rfl
  have hc : PTime fun y : X × ℕ => decide (k ≠ A.tm.k₀ ∨ s y.1 + B y.1 + 2 ≤ y.2) :=
    ((PTime.const' (decide (k ≠ A.tm.k₀))).or'
      ((((hs.comp' PTime.fst').add' (hB.comp' PTime.fst')).add' (PTime.const' 2)).ble' PTime.snd')).of_eq
      fun y => by simp
  have hl := (PTime.list_filter hc).comp' ((PTime.id' (α := X)).pair' (PTime.list_range hH hHb))
  have hf : PTime fun p : X × ℕ => ([cvar 0 (C.kidx k) p.2], [[0]]) :=
    (PTime.singleton.comp' (ptime_cvar (PTime.const' 0) (PTime.const' _) PTime.snd')).pair' (PTime.const' _)
  exact (PTime.map' hf hl).of_eq fun x => rfl

theorem ptime_famView {H m : X → ℕ} (hH : PTime H) (hm : PTime m) (hmb : PolyBdd psize m) :
    PTime fun x => C.famView (H x) (m x) := by
  have hf : PTime fun z : X × ℕ => C.ks.flatMap fun k => (List.range (dA A)).map fun i =>
      ([uvar z.2, cref (H z.1) z.2 (C.kidx k) i], C.viewTab k i) :=
    PTime.constFlatMap C.ks _ fun k => PTime.constMap (List.range (dA A)) _ fun i =>
      (PTime.cons'.comp' ((ptime_uvar PTime.snd').pair' (PTime.singleton.comp'
        (ptime_cref (hH.comp' PTime.fst') PTime.snd' (PTime.const' _) (PTime.const' _))))).pair'
        (PTime.const' _)
  exact (PTime.flatMap' hf (PTime.list_range (hm.add' (PTime.const' 1))
    (hmb.add (PolyBdd.const 1)))).of_eq fun x => rfl

theorem ptime_famCtl {m : X → ℕ} (hm : PTime m) (hmb : PolyBdd psize m) :
    PTime fun x => C.famCtl (m x) := by
  have hf : PTime fun p : X × ℕ => ([uvar p.2, uvar (p.2 + 1)], C.ctlTab) :=
    (PTime.cons'.comp' ((ptime_uvar PTime.snd').pair' (PTime.singleton.comp'
      (ptime_uvar (PTime.snd'.add' (PTime.const' 1)))))).pair' (PTime.const' _)
  exact (PTime.map' hf (PTime.list_range hm hmb)).of_eq fun x => rfl

theorem ptime_famStep {H m : X → ℕ} (hH : PTime H) (hHb : PolyBdd psize H) (hm : PTime m)
    (hmb : PolyBdd psize m) : PTime fun x => C.famStep (H x) (m x) := by
  refine (PTime.constFlatMap C.ks (fun k x => (List.range (m x)).flatMap fun t => (List.range (H x)).map
    fun i' => (uvar t :: ((List.range (2 * dA A + 1)).map fun q => cref (H x) t (C.kidx k) (i' - dA A + q)) ++
          [cvar (t + 1) (C.kidx k) i'],
        (((List.range (2 * dA A + 1)).map (C.stepTab k)).getD (min i' (2 * dA A)) []))) (fun k => ?_)).of_eq
    fun x => rfl
  have hx : PTime fun w : (X × ℕ) × ℕ => H w.1.1 := hH.comp' (PTime.fst'.comp' PTime.fst')
  have ht : PTime fun w : (X × ℕ) × ℕ => w.1.2 := PTime.snd'.comp' PTime.fst'
  have hi : PTime fun w : (X × ℕ) × ℕ => w.2 := PTime.snd'
  have hq : PTime fun w : (X × ℕ) × ℕ => uvar w.1.2 :: ((List.range (2 * dA A + 1)).map fun q =>
      cref (H w.1.1) w.1.2 (C.kidx k) (w.2 - dA A + q)) :=
    PTime.cons'.comp' ((ptime_uvar ht).pair' (PTime.constMap (List.range (2 * dA A + 1)) _ fun q =>
      ptime_cref hx ht (PTime.const' _) ((hi.sub' (PTime.const' _)).add' (PTime.const' q))))
  have hmin : PTime fun w : (X × ℕ) × ℕ => min w.2 (2 * dA A) :=
    (hi.sub' (hi.sub' (PTime.const' (2 * dA A)))).of_eq fun w => by omega
  have hel : PTime fun w : (X × ℕ) × ℕ => (uvar w.1.2 :: ((List.range (2 * dA A + 1)).map fun q =>
      cref (H w.1.1) w.1.2 (C.kidx k) (w.2 - dA A + q)) ++ [cvar (w.1.2 + 1) (C.kidx k) w.2],
      (((List.range (2 * dA A + 1)).map (C.stepTab k)).getD (min w.2 (2 * dA A)) [])) :=
    (PTime.append' hq (PTime.singleton.comp' (ptime_cvar (ht.add' (PTime.const' 1)) (PTime.const' _) hi))).pair'
      ((ptime_constGetD (((List.range (2 * dA A + 1)).map (C.stepTab k))) []).comp'
        hmin)
  have hin : PTime fun y : X × ℕ => (List.range (H y.1)).map fun i' => (uvar y.2 :: ((List.range (2 * dA A + 1)).map
      fun q => cref (H y.1) y.2 (C.kidx k) (i' - dA A + q)) ++ [cvar (y.2 + 1) (C.kidx k) i'],
      (((List.range (2 * dA A + 1)).map (C.stepTab k)).getD (min i' (2 * dA A)) [])) :=
    PTime.map' (f := fun w : (X × ℕ) × ℕ => _) hel ((PTime.list_range hH hHb).comp' PTime.fst')
  exact (PTime.flatMap' hin (PTime.list_range hm hmb)).of_eq fun x => rfl

theorem ptime_famFinal {H m : X → ℕ} (hH : PTime H) (hm : PTime m) :
    PTime fun x => C.famFinal (H x) (m x) := by
  have h1 : PTime fun x => ([uvar (m x)], (C.views.filter fun u => decide (u.l = none ∧ u.var = A.tm.initialState)).map
      fun u => [C.ucode u]) :=
    (PTime.singleton.comp' (ptime_uvar hm)).pair' (PTime.const' _)
  have h2 : PTime fun x => C.ks.flatMap fun k => (if k = A.tm.k₁ then
        [([cref (H x) (m x) (C.kidx k) 0], [[C.outC .b1]]), ([cref (H x) (m x) (C.kidx k) 1], [[C.outC .N]]),
          ([cref (H x) (m x) (C.kidx k) 2], [[0]])]
      else [([cref (H x) (m x) (C.kidx k) 0], [[0]])]) := by
    refine PTime.constFlatMap C.ks _ fun k => ?_
    by_cases hk : k = A.tm.k₁
    · simp only [if_pos hk]
      exact (PTime.constMap [(0, C.outC .b1), (1, C.outC .N), (2, 0)] (fun p x =>
        ([cref (H x) (m x) (C.kidx k) p.1], [[p.2]])) fun p =>
        (PTime.singleton.comp' (ptime_cref hH hm (PTime.const' _) (PTime.const' _))).pair' (PTime.const' _)).of_eq
        fun x => rfl
    · simp only [if_neg hk]
      exact (PTime.singleton.comp' ((PTime.singleton.comp' (ptime_cref hH hm (PTime.const' _) (PTime.const' _))).pair'
        (PTime.const' _))).of_eq fun x => rfl
  exact (PTime.cons'.comp' (h1.pair' h2)).of_eq fun x => rfl

/-- **The tableau generator is polynomial time.** -/
theorem ptime_tabInst {ac : X → List ℕ} {B m : X → ℕ} (hac : PTime ac) (hB : PTime B) (hm : PTime m)
    (hBb : PolyBdd psize B) (hmb : PolyBdd psize m) : PTime fun x => tabInst C (ac x) (B x) (m x) := by
  have hlen : PTime fun x => (ac x).length := PTime.list_length.comp' hac
  have hlenb : PolyBdd psize fun x => (ac x).length :=
    PolyBdd.of_le (fun x => length_le_psize' (ac x)) hac.psize_le
  have hH : PTime fun x => hgt A (ac x).length (B x) (m x) :=
    (((hlen.add' hB).add' (PTime.const' 2)).add' (hm.mul' (PTime.const' (dA A)))).of_eq fun x => rfl
  have hHb : PolyBdd psize fun x => hgt A (ac x).length (B x) (m x) :=
    PolyBdd.of_le (fun x => Nat.le_refl _)
      ((((hlenb.add hBb).add (PolyBdd.const 2)).add (hmb.mul (PolyBdd.const (dA A)))))
  exact (((((((((PTime.const' C.famZ).append' (PTime.const' C.famInitView)).append'
    ((ptime_famInput C).comp' hac)).append' (ptime_famWit C hlen hB hBb)).append'
    (ptime_famBlank C hH hHb hlen hB)).append' (ptime_famView C hH hm hmb)).append'
    (ptime_famCtl C hm hmb)).append' (ptime_famStep C hH hHb hm hmb)).append'
    (ptime_famFinal C hH hm)).of_eq fun x => rfl

end Fam

/-! ## 6. The reduction instance and the equivalence -/

section Main
variable {α : Type} [Enc α] {R : α × ℕ → Bool}
  (T : TM2ComputableInPolyTime (fun p : α × ℕ => ser (enc p)) (fun b : Bool => ser (enc b)) R)
  [DecidableEq T.toTM2ComputableAux.tm.Λ] [DecidableEq T.toTM2ComputableAux.tm.σ]

/-- The instance of the reduction: `B = (psize a + c)^c` witness bits, time `m` = the time polynomial at the admissible input length bound. -/
def instOf (C : Codes T.toTM2ComputableAux) (c : ℕ) (a : α) : TInst :=
  tabInst C (serCodes a) ((psize a + c) ^ c) (T.time.eval (2 + (serCodes a).length + (psize a + c) ^ c))

theorem ptime_psize : PTime fun a : α => psize a := ⟨_, PT.sz, fun a => rfl⟩

/-- **The generator `a ↦ instOf a` is polynomial time.** -/
theorem ptime_instOf [SerPT α] (C : Codes T.toTM2ComputableAux) (c : ℕ) : PTime (instOf T C c) := by
  have hser : PTime fun a : α => serCodes a := SerPT.ser_pt
  have hB : PTime fun a : α => (psize a + c) ^ c :=
    PTime.nat_pow_bdd (ptime_psize.add' (PTime.const' c)) (PTime.const' c) (PolyBdd.const c)
  have hBb : PolyBdd psize fun a : α => (psize a + c) ^ c := ⟨c, fun a => le_rfl⟩
  have hlenb : PolyBdd psize fun a : α => (serCodes a).length :=
    PolyBdd.of_le (fun a => length_le_psize' (serCodes a)) hser.psize_le
  have hm : PTime fun a : α => T.time.eval (2 + (serCodes a).length + (psize a + c) ^ c) :=
    (ptime_polyEval T.time).comp' (((PTime.const' 2).add' (PTime.list_length.comp' hser)).add' hB)
  have hmb : PolyBdd psize fun a : α => T.time.eval (2 + (serCodes a).length + (psize a + c) ^ c) :=
    polyBdd_polyEval T.time (((PolyBdd.const 2).add hlenb).add hBb)
  exact ptime_tabInst C hser hB hm hBb hmb

theorem time_le_inst (a : α) (w B : ℕ) (h : Nat.size w ≤ B) :
    T.time.eval (ser (enc (a, w))).length ≤ T.time.eval (2 + (serCodes a).length + B) :=
  polyEval_mono T.time (ser_length_witness a w B h)

/-- **The reduction is correct**: `a ∈ L ↔ instOf a ∈ TCSP` (for `C.Good`; `Codes.ofFinite_good` supplies it). -/
theorem inst_iff (C : Codes T.toTM2ComputableAux) (hC : C.Good) {L : Set α} (c : ℕ)
    (hc : ∀ a, a ∈ L ↔ ∃ w : ℕ, Nat.size w ≤ (psize a + c) ^ c ∧ R (a, w) = true) (a : α) :
    a ∈ L ↔ instOf T C c a ∈ TCSP := by
  rw [hc a]
  constructor
  · intro h
    have h1 := clComplete T C a ((psize a + c) ^ c) (T.time.eval (2 + (serCodes a).length + (psize a + c) ^ c))
    unfold ClCompleteStmt at h1
    exact h1 hC (fun w hw => time_le_inst T a w _ hw) h
  · intro h
    have h1 := clSound T C a ((psize a + c) ^ c) (T.time.eval (2 + (serCodes a).length + (psize a + c) ^ c))
    unfold ClSoundStmt at h1
    exact h1 hC h

/-- With the noncomputable codes of `Codes.ofFinite`, from `NPtm`-style data. -/
theorem inst_iff_fin (hfin : ∀ k, Finite (T.toTM2ComputableAux.tm.Γ k)) {L : Set α} (c : ℕ)
    (hc : ∀ a, a ∈ L ↔ ∃ w : ℕ, Nat.size w ≤ (psize a + c) ^ c ∧ R (a, w) = true) (a : α) :
    a ∈ L ↔ instOf T (Codes.ofFinite T.toTM2ComputableAux hfin) c a ∈ TCSP :=
  inst_iff T _ (Codes.ofFinite_good _ hfin) c hc a

end Main

end LonelyCx

#print axioms LonelyCx.ptime_tabInst
#print axioms LonelyCx.ptime_instOf
#print axioms LonelyCx.inst_iff
#print axioms LonelyCx.inst_iff_fin
#print axioms LonelyCx.ser_length_witness
#print axioms LonelyCx.polyBdd_polyEval
#print axioms LonelyCx.polyEval_mono
