/-
# A cost semantics for the function algebra `PT` (complexity layer, Stage I)

STATUS: cost semantics; not a machine; Turing-machine soundness not formalised.

Imports `CxCore` (and through it Mathlib).

What this file does.  `PT` (CxCore) is an inductive predicate on functions `D → D`.  Here the same 19
constructors are given as a deep embedding, the inductive type `Code` of terms, with an evaluation
function `Code.eval` and a cost function `Code.cost : Code → D → ℕ`.

* `Code.pt`, `PT.exists_code`, `PT_iff_code`: a function is in `PT` exactly when it is the evaluation
  of a `Code` term.
* `Code.cost` charges every primitive a bit cost that is written generously (linear for projections,
  addition and subtraction; quadratic for multiplication, division, bit length and the list
  primitives; additive for composition, pairing and branching; summed over the rounds for `mapP`
  and `iter`).  The cost of `iter` is summed over the rounds of the clipped iteration.
* `Code.cost_poly`: for every term the cost is bounded by `(|x| + c)^c` (`PolyBdd D.size`).
* `PTime.cost`: a `PTime` function has a realiser term whose cost on encodings is polynomial in `psize`.

What is not done.  `cost` is a definition, not the step count of a machine.  A different table entry
would give a different (still polynomial) statement.  Nothing here mentions a Turing machine.
-/
import LRSpectrumFull.CxCore

namespace LonelyCx

/-! ## 1. Terms and evaluation -/

/-- Deep embedding of the 19 constructors of `PT`. -/
inductive Code : Type
  | id : Code
  | const (d : D) : Code
  | fst : Code
  | snd : Code
  | pair (f g : Code) : Code
  | comp (f g : Code) : Code
  | add : Code
  | sub : Code
  | mul : Code
  | div : Code
  | sz : Code
  | isPair : Code
  | cond (c f g : Code) : Code
  | mapP (f : Code) : Code
  | sumL : Code
  | prodL : Code
  | joinL : Code
  | enumL : Code
  | iter (c : ℕ) (g h cnt : Code) : Code

/-- Evaluation: clause by clause the functions of the `PT` constructors. -/
def Code.eval : Code → D → D
  | .id => fun x => x
  | .const d => fun _ => d
  | .fst => D.fst
  | .snd => D.snd
  | .pair f g => fun x => D.p (f.eval x) (g.eval x)
  | .comp f g => fun x => f.eval (g.eval x)
  | .add => fun x => D.n (x.fst.toNat + x.snd.toNat)
  | .sub => fun x => D.n (x.fst.toNat - x.snd.toNat)
  | .mul => fun x => D.n (x.fst.toNat * x.snd.toNat)
  | .div => fun x => D.n (x.fst.toNat / x.snd.toNat)
  | .sz => fun x => D.n x.size
  | .isPair => D.isPairD
  | .cond c f g => fun x => if c.eval x = D.n 0 then g.eval x else f.eval x
  | .mapP f => fun x => D.ofList (x.snd.toList.map fun e => f.eval (D.p x.fst e))
  | .sumL => fun x => D.n (x.toList.map D.toNat).sum
  | .prodL => fun x => D.n (x.toList.map D.toNat).prod
  | .joinL => fun x => D.ofList (x.toList.map D.toList).flatten
  | .enumL => fun x => D.ofList (D.enumAux 0 x.toList)
  | .iter c g h cnt => iterC c g.eval h.eval cnt.eval

theorem Code.pt (e : Code) : PT e.eval := by
  induction e with
  | id => exact PT.id
  | const d => exact PT.const d
  | fst => exact PT.fst
  | snd => exact PT.snd
  | pair f g ihf ihg => exact PT.pair ihf ihg
  | comp f g ihf ihg => exact PT.comp (f := f.eval) (g := g.eval) ihf ihg
  | add => exact PT.add
  | sub => exact PT.sub
  | mul => exact PT.mul
  | div => exact PT.div
  | sz => exact PT.sz
  | isPair => exact PT.isPair
  | cond c f g ihc ihf ihg => exact PT.cond ihc ihf ihg
  | mapP f ihf => exact PT.mapP ihf
  | sumL => exact PT.sumL
  | prodL => exact PT.prodL
  | joinL => exact PT.joinL
  | enumL => exact PT.enumL
  | iter c g h cnt ihg ihh ihc => exact PT.iter c ihg ihh ihc

theorem PT.exists_code {f : D → D} (hf : PT f) : ∃ e : Code, e.eval = f := by
  induction hf with
  | id => exact ⟨.id, rfl⟩
  | const d => exact ⟨.const d, rfl⟩
  | fst => exact ⟨.fst, rfl⟩
  | snd => exact ⟨.snd, rfl⟩
  | pair _ _ ihf ihg =>
    obtain ⟨e1, rfl⟩ := ihf
    obtain ⟨e2, rfl⟩ := ihg
    exact ⟨.pair e1 e2, rfl⟩
  | comp _ _ ihf ihg =>
    obtain ⟨e1, rfl⟩ := ihf
    obtain ⟨e2, rfl⟩ := ihg
    exact ⟨.comp e1 e2, rfl⟩
  | add => exact ⟨.add, rfl⟩
  | sub => exact ⟨.sub, rfl⟩
  | mul => exact ⟨.mul, rfl⟩
  | div => exact ⟨.div, rfl⟩
  | sz => exact ⟨.sz, rfl⟩
  | isPair => exact ⟨.isPair, rfl⟩
  | cond _ _ _ ihc ihf ihg =>
    obtain ⟨e1, rfl⟩ := ihc
    obtain ⟨e2, rfl⟩ := ihf
    obtain ⟨e3, rfl⟩ := ihg
    exact ⟨.cond e1 e2 e3, rfl⟩
  | mapP _ ihf =>
    obtain ⟨e1, rfl⟩ := ihf
    exact ⟨.mapP e1, rfl⟩
  | sumL => exact ⟨.sumL, rfl⟩
  | prodL => exact ⟨.prodL, rfl⟩
  | joinL => exact ⟨.joinL, rfl⟩
  | enumL => exact ⟨.enumL, rfl⟩
  | iter c _ _ _ ihg ihh ihc =>
    obtain ⟨e1, rfl⟩ := ihg
    obtain ⟨e2, rfl⟩ := ihh
    obtain ⟨e3, rfl⟩ := ihc
    exact ⟨.iter c e1 e2 e3, rfl⟩

theorem PT_iff_code {f : D → D} : PT f ↔ ∃ e : Code, e.eval = f :=
  ⟨PT.exists_code, fun ⟨e, he⟩ => he ▸ e.pt⟩

/-! ## 2. The states of the clipped iteration, and the cost -/

/-- The `i`-th state of the clipped iteration of `iterC`. -/
def iterSt (c : ℕ) (g h : D → D) (x : D) (i : ℕ) : D :=
  (fun s => D.clip ((x.size + c) ^ c) (h (D.p x s)))^[i] (D.clip ((x.size + c) ^ c) (g x))

theorem iterC_eq (c : ℕ) (g h cnt : D → D) (x : D) :
    iterC c g h cnt x = iterSt c g h x (min (cnt x).toNat ((x.size + c) ^ c)) := rfl

theorem iterSt_size_le (c : ℕ) (g h : D → D) (x : D) (i : ℕ) :
    (iterSt c g h x i).size ≤ (x.size + c) ^ c + 1 := by
  cases i with
  | zero => exact D.size_clip_le _ _
  | succ i =>
    unfold iterSt
    rw [Function.iterate_succ_apply']
    exact D.size_clip_le _ _

/-- The cost table.  With `s = |x| + 1`: projections, `isPair`, `add`, `sub` cost `s`; `mul`, `div`,
`sz` and the four list primitives cost `s^2`; `pair`, `comp`, `cond` add the costs of the parts and a
linear overhead; `mapP` and `iter` sum the cost of the body over the calls.  The setup of `iter`
(computing the clock `B = (|x|+c)^c`) is charged `(|x|+c+1)^(c+2)`; each round is charged the cost of
`h`, the size of its output (the clip test), `B` (copying the state) and `s`. -/
def Code.cost : Code → D → ℕ
  | .id => fun _ => 1
  | .const d => fun _ => d.size + 1
  | .fst => fun x => x.size + 1
  | .snd => fun x => x.size + 1
  | .pair f g => fun x => f.cost x + g.cost x + 2 * (x.size + 1)
  | .comp f g => fun x => g.cost x + f.cost (g.eval x) + 1
  | .add => fun x => x.size + 1
  | .sub => fun x => x.size + 1
  | .mul => fun x => (x.size + 1) * (x.size + 1)
  | .div => fun x => (x.size + 1) * (x.size + 1)
  | .sz => fun x => (x.size + 1) * (x.size + 1)
  | .isPair => fun x => x.size + 1
  | .cond c f g => fun x =>
      (x.size + 1) + c.cost x + (if c.eval x = D.n 0 then g.cost x else f.cost x)
  | .mapP f => fun x =>
      (x.size + 1) * (x.size + 1) + (x.snd.toList.map fun e => f.cost (D.p x.fst e)).sum
  | .sumL => fun x => (x.size + 1) * (x.size + 1)
  | .prodL => fun x => (x.size + 1) * (x.size + 1)
  | .joinL => fun x => (x.size + 1) * (x.size + 1)
  | .enumL => fun x => (x.size + 1) * (x.size + 1)
  | .iter c g h cnt => fun x =>
      g.cost x + cnt.cost x + (x.size + (c + 1)) ^ (c + 2) +
      ((List.range (min (cnt.eval x).toNat ((x.size + c) ^ c))).map fun i =>
        h.cost (D.p x (iterSt c g.eval h.eval x i)) +
        (h.eval (D.p x (iterSt c g.eval h.eval x i))).size + (x.size + c) ^ c + (x.size + 1)).sum

/-! ## 3. Polynomial cost -/

theorem sum_map_le_mul {α : Type} (l : List α) (f : α → ℕ) (M : ℕ) (h : ∀ a ∈ l, f a ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  have := List.sum_le_card_nsmul (l.map f) M (by simpa using h)
  simpa using this

theorem polyBdd_pow {α : Type} {sz : α → ℕ} {W : α → ℕ} (hW : PolyBdd sz W) (k : ℕ) :
    PolyBdd sz fun a => (W a + k) ^ k :=
  PolyBdd.comp (sz' := fun n : ℕ => n) (F := fun n : ℕ => (n + k) ^ k) (G := W)
    ⟨k, fun _ => le_rfl⟩ hW

theorem size_pair_snd_le {x e : D} (he : e ∈ x.snd.toList) : (D.p x.fst e).size ≤ x.size := by
  cases x with
  | n a => simp [D.snd, D.toList] at he
  | p a b =>
    have h1 : e ∈ b.toList := he
    have := D.size_le_of_mem_toList h1
    simp only [D.fst, D.size]
    omega

/-- **Cost metatheorem.**  Every term has polynomially bounded cost. -/
theorem Code.cost_poly (e : Code) : PolyBdd D.size e.cost := by
  have hs : PolyBdd D.size fun x : D => x.size + 1 := PolyBdd.self.add (PolyBdd.const 1)
  have hss : PolyBdd D.size fun x : D => (x.size + 1) * (x.size + 1) := hs.mul hs
  induction e with
  | id => exact PolyBdd.const 1
  | const d => exact PolyBdd.const (d.size + 1)
  | fst => exact hs
  | snd => exact hs
  | pair f g ihf ihg =>
    exact ((ihf.add ihg).add ((PolyBdd.const 2).mul hs))
  | comp f g ihf ihg =>
    exact (ihg.add (ihf.comp (Code.pt g).size_le)).add (PolyBdd.const 1)
  | add => exact hs
  | sub => exact hs
  | mul => exact hss
  | div => exact hss
  | sz => exact hss
  | isPair => exact hs
  | cond c f g ihc ihf ihg =>
    refine PolyBdd.of_le (fun x => ?_) (((hs.add ihc).add ihf).add ihg)
    show (x.size + 1) + c.cost x + (if c.eval x = D.n 0 then g.cost x else f.cost x) ≤ _
    split_ifs <;> omega
  | mapP f ihf =>
    obtain ⟨k, hk⟩ := ihf
    have hP : PolyBdd D.size fun x : D => (x.size + k) ^ k := ⟨k, fun _ => le_rfl⟩
    refine PolyBdd.of_le (fun x => ?_) (hss.add (PolyBdd.self.mul hP))
    show (x.size + 1) * (x.size + 1) + (x.snd.toList.map fun e => f.cost (D.p x.fst e)).sum ≤ _
    have h1 : (x.snd.toList.map fun e => f.cost (D.p x.fst e)).sum ≤
        x.snd.toList.length * (x.size + k) ^ k := by
      refine sum_map_le_mul _ _ _ (fun e he => ?_)
      exact (hk _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (size_pair_snd_le he) k) k)
    have h2 : x.snd.toList.length ≤ x.size :=
      (D.length_toList_le x.snd).trans (D.size_snd_le x)
    have h3 : x.snd.toList.length * (x.size + k) ^ k ≤ x.size * (x.size + k) ^ k :=
      Nat.mul_le_mul_right _ h2
    omega
  | sumL => exact hss
  | prodL => exact hss
  | joinL => exact hss
  | enumL => exact hss
  | iter c g h cnt ihg ihh ihc =>
    obtain ⟨kh, hkh⟩ := ihh
    obtain ⟨kh', hkh'⟩ := (Code.pt h).size_le
    have hB : PolyBdd D.size fun x : D => (x.size + c) ^ c := ⟨c, fun _ => le_rfl⟩
    have hW : PolyBdd D.size fun x : D => x.size + (x.size + c) ^ c + 2 :=
      (PolyBdd.self.add hB).add (PolyBdd.const 2)
    have hT : PolyBdd D.size fun x : D =>
        ((x.size + (x.size + c) ^ c + 2 + kh) ^ kh + (x.size + (x.size + c) ^ c + 2 + kh') ^ kh') +
          (x.size + c) ^ c + (x.size + 1) :=
      (((polyBdd_pow hW kh).add (polyBdd_pow hW kh')).add hB).add hs
    have hS : PolyBdd D.size fun x : D => (x.size + (c + 1)) ^ (c + 2) :=
      PolyBdd.of_pow (c + 1) (c + 2) fun _ => le_rfl
    refine PolyBdd.of_le (fun x => ?_) (((ihg.add ihc).add hS).add (hB.mul hT))
    show g.cost x + cnt.cost x + (x.size + (c + 1)) ^ (c + 2) +
      ((List.range (min (cnt.eval x).toNat ((x.size + c) ^ c))).map fun i =>
        h.cost (D.p x (iterSt c g.eval h.eval x i)) +
        (h.eval (D.p x (iterSt c g.eval h.eval x i))).size + (x.size + c) ^ c + (x.size + 1)).sum ≤ _
    have hterm : ∀ i ∈ List.range (min (cnt.eval x).toNat ((x.size + c) ^ c)),
        h.cost (D.p x (iterSt c g.eval h.eval x i)) +
        (h.eval (D.p x (iterSt c g.eval h.eval x i))).size + (x.size + c) ^ c + (x.size + 1) ≤
        ((x.size + (x.size + c) ^ c + 2 + kh) ^ kh + (x.size + (x.size + c) ^ c + 2 + kh') ^ kh') +
          (x.size + c) ^ c + (x.size + 1) := by
      intro i _
      have hsz : (D.p x (iterSt c g.eval h.eval x i)).size ≤ x.size + (x.size + c) ^ c + 2 := by
        have := iterSt_size_le c g.eval h.eval x i
        simp only [D.size]
        omega
      have h1 := (hkh (D.p x (iterSt c g.eval h.eval x i))).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hsz kh) kh)
      have h2 : (h.eval (D.p x (iterSt c g.eval h.eval x i))).size ≤
          (x.size + (x.size + c) ^ c + 2 + kh') ^ kh' :=
        (hkh' (D.p x (iterSt c g.eval h.eval x i))).trans
          (Nat.pow_le_pow_left (Nat.add_le_add_right hsz kh') kh')
      omega
    have h3 := sum_map_le_mul _ _ _ hterm
    rw [List.length_range] at h3
    have h4 : min (cnt.eval x).toNat ((x.size + c) ^ c) *
        (((x.size + (x.size + c) ^ c + 2 + kh) ^ kh + (x.size + (x.size + c) ^ c + 2 + kh') ^ kh') +
          (x.size + c) ^ c + (x.size + 1)) ≤ (x.size + c) ^ c *
        (((x.size + (x.size + c) ^ c + 2 + kh) ^ kh + (x.size + (x.size + c) ^ c + 2 + kh') ^ kh') +
          (x.size + c) ^ c + (x.size + 1)) :=
      Nat.mul_le_mul_right _ (min_le_right _ _)
    omega

/-- A `PTime` function has a realiser term of polynomial cost on encodings. -/
theorem PTime.cost {α β : Type} [Enc α] [Enc β] {f : α → β} (hf : PTime f) :
    ∃ e : Code, (∀ a : α, e.eval (enc a) = enc (f a)) ∧ PolyBdd psize fun a : α => e.cost (enc a) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨e, rfl⟩ := hF.exists_code
  obtain ⟨c, hc⟩ := e.cost_poly
  exact ⟨e, hFe, c, fun a => hc (enc a)⟩

end LonelyCx

#print axioms LonelyCx.Code.pt
#print axioms LonelyCx.PT.exists_code
#print axioms LonelyCx.PT_iff_code
#print axioms LonelyCx.iterC_eq
#print axioms LonelyCx.iterSt_size_le
#print axioms LonelyCx.Code.cost_poly
#print axioms LonelyCx.PTime.cost
