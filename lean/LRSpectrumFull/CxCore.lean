/-
# A function algebra `PT` as a stand-in for polynomial time (complexity layer, Stage 0)

Imports Mathlib only.

IMPORTANT STATUS NOTE.  `PT` is a *syntactic stand-in for polynomial time*: an inductive predicate
on functions `D → D` of binary trees of natural numbers, with a small list of constructors, each of
which is (on paper) a polynomial-time operation on standard binary encodings.  The statement
"every `PT` function is computable in polynomial time on a multitape Turing machine" (soundness,
`PT ⊆ FP`) is the routine induction over the constructors; it is not proved in this file; the Turing-machine statement is `PT.tm2` in `TM2U.lean` (multi-stack, Mathlib's `TM2ComputableInPolyTime`).  What the
kernel checks is membership in `PT`, the output-size metatheorem `PT.size_le` (every `PT` function
has polynomially bounded output size, with an explicit normal form `(s + c)^c`), and the closure
properties and library lemmas below.

Contents.
* `D`, `D.size` : trees, with `size (n a) = Nat.size a + 1`, `size (p a b) = size a + size b + 1`.
* `PT` : the algebra (19 constructors), including five list primitives and a clipped iteration.
* `PolyBdd` : the single polynomial normal form `f a ≤ (sz a + c)^c`, with closure lemmas.
* `PT.size_le` : the metatheorem.
* `Enc`, `PTime` : the typed layer; closure under composition, pairing, projection, branching.
* arithmetic, Booleans, the five list primitives and the derived list operations.
* `PTime.iterate`, `PTime.list_range`, `PTime.powList`, `PTime.nat_pow_bdd`: the only uses of the
  clipped iteration constructor.
-/
import Mathlib

namespace LonelyCx

/-! ## 0. Two small arithmetic lemmas on `Nat.size` -/

theorem size_mul_le' (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_add_le' (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha : a < 2 ^ max (Nat.size a) (Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max (Nat.size a) (Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  omega

theorem size_le_self' (a : ℕ) : Nat.size a ≤ a := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

theorem size_sum_le' (l : List ℕ) : Nat.size l.sum ≤ (l.map Nat.size).sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    have := size_add_le' a l.sum
    have h1 : max (Nat.size a) (Nat.size l.sum) ≤ Nat.size a + Nat.size l.sum := max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)
    omega

theorem size_prod_le' (l : List ℕ) : Nat.size l.prod ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have := size_mul_le' a l.prod
    omega

/-! ## 1. The data universe -/

/-- Binary trees with natural-number leaves.  Lists are right-nested `p`, terminated by `n 0`. -/
inductive D : Type
  | n : ℕ → D
  | p : D → D → D
  deriving DecidableEq, Repr

namespace D

/-- Size: binary length of every leaf (`Nat.size`) plus one per node. -/
def size : D → ℕ
  | n a   => Nat.size a + 1
  | p a b => size a + size b + 1

def toNat : D → ℕ | n a => a | p _ _ => 0
def fst : D → D | p a _ => a | n _ => n 0
def snd : D → D | p _ b => b | n _ => n 0
def isPairD : D → D | p _ _ => n 1 | n _ => n 0

/-- Read a `D` as a list (junk leaves end the list). -/
def toList : D → List D
  | p a b => a :: toList b
  | n _   => []

def ofList : List D → D
  | []     => n 0
  | a :: l => p a (ofList l)

/-- `[(i, d₀), (i+1, d₁), …]`, indices as leaves. -/
def enumAux : ℕ → List D → List D
  | _, []     => []
  | i, d :: l => p (n i) d :: enumAux (i + 1) l

/-- Clip to `n 0` when larger than `B`. -/
def clip (B : ℕ) (d : D) : D := if d.size ≤ B then d else n 0

theorem size_pos (d : D) : 1 ≤ d.size := by cases d <;> simp [size]

theorem toList_ofList (l : List D) : (ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ofList, toList, ih]

theorem ofList_toList_of_mem (l : List D) : ofList l = ofList l := rfl

theorem sum_size_toList_le (d : D) : ((d.toList).map size).sum ≤ d.size := by
  induction d with
  | n a => simp [toList]
  | p a b iha ihb => simp only [toList, List.map_cons, List.sum_cons, size]; omega

theorem length_toList_le (d : D) : d.toList.length ≤ d.size := by
  induction d with
  | n a => simp [toList]
  | p a b iha ihb =>
    have := size_pos a
    simp only [toList, List.length_cons, size]; omega

theorem size_le_of_mem_toList {e d : D} (h : e ∈ d.toList) : e.size ≤ d.size := by
  have h1 := List.single_le_sum (l := (d.toList).map size) (fun x _ => Nat.zero_le x) e.size
    (List.mem_map_of_mem h)
  exact h1.trans (sum_size_toList_le d)

theorem size_ofList (l : List D) :
    (ofList l).size = (l.map size).sum + l.length + 1 := by
  induction l with
  | nil => simp [ofList, size]
  | cons a l ih => simp only [ofList, size, ih, List.map_cons, List.sum_cons, List.length_cons]; omega

theorem size_ofList_le (l : List D) (B : ℕ) (h : ∀ e ∈ l, e.size ≤ B) :
    (ofList l).size ≤ l.length * (B + 1) + 1 := by
  rw [size_ofList]
  have h1 : (l.map size).sum ≤ l.length * B := by
    have := List.sum_le_card_nsmul (l.map size) B (by simpa using h)
    simpa using this
  have : l.length * (B + 1) = l.length * B + l.length := by ring
  omega

theorem size_fst_le (d : D) : d.fst.size ≤ d.size := by
  cases d <;> simp [fst, size]; try omega

theorem size_snd_le (d : D) : d.snd.size ≤ d.size := by
  cases d <;> simp [snd, size]; try omega

theorem size_toNat_le (d : D) : Nat.size d.toNat ≤ d.size := by
  cases d with
  | n a => simp [toNat, size]
  | p a b => simp [toNat, size]

theorem size_clip_le (B : ℕ) (d : D) : (clip B d).size ≤ B + 1 := by
  unfold clip; split_ifs with h
  · omega
  · simp [size]

theorem clip_of_le {B : ℕ} {d : D} (h : d.size ≤ B) : clip B d = d := by
  simp [clip, h]

end D

/-- Clocked iteration: at most `(|x|+c)^c` rounds, every state clipped to size `(|x|+c)^c`.
The clock makes every instance visibly polynomial; the typed lemma `PTime.iterate` removes it. -/
def iterC (c : ℕ) (g h cnt : D → D) (x : D) : D :=
  let B := (x.size + c) ^ c
  (fun s => D.clip B (h (D.p x s)))^[min (cnt x).toNat B] (D.clip B (g x))

/-- **The class `PT`**: 19 constructors, no side conditions.  Each constructor is a polynomial-time
operation on standard encodings; the corresponding Turing-machine statement is `PT.tm2` in `TM2U.lean`
(not proved in this file).  `mapP`, `sumL`, `prodL`, `joinL`, `enumL` are list
primitives added on purpose: each costs one line of the paper induction and saves a clip-elimination
proof.  `iter` is the only loop. -/
inductive PT : (D → D) → Prop
  | id                    : PT fun x => x
  | const (d : D)         : PT fun _ => d
  | fst                   : PT D.fst
  | snd                   : PT D.snd
  | pair {f g : D → D}    : PT f → PT g → PT fun x => D.p (f x) (g x)
  | comp {f g : D → D}    : PT f → PT g → PT fun x => f (g x)
  | add                   : PT fun x => D.n (x.fst.toNat + x.snd.toNat)
  | sub                   : PT fun x => D.n (x.fst.toNat - x.snd.toNat)
  | mul                   : PT fun x => D.n (x.fst.toNat * x.snd.toNat)
  | div                   : PT fun x => D.n (x.fst.toNat / x.snd.toNat)
  | sz                    : PT fun x => D.n x.size
  | isPair                : PT D.isPairD
  | cond {c f g : D → D}  : PT c → PT f → PT g → PT fun x => if c x = D.n 0 then g x else f x
  | mapP {f : D → D}      : PT f → PT fun x => D.ofList (x.snd.toList.map fun e => f (D.p x.fst e))
  | sumL                  : PT fun x => D.n (x.toList.map D.toNat).sum
  | prodL                 : PT fun x => D.n (x.toList.map D.toNat).prod
  | joinL                 : PT fun x => D.ofList (x.toList.map D.toList).flatten
  | enumL                 : PT fun x => D.ofList (D.enumAux 0 x.toList)
  | iter (c : ℕ) {g h cnt : D → D} : PT g → PT h → PT cnt → PT (iterC c g h cnt)

theorem PT.congr {f g : D → D} (hf : PT f) (h : ∀ x, f x = g x) : PT g := by
  have : f = g := funext h
  exact this ▸ hf

/-! ## 2. The polynomial normal form -/

/-- The uniform polynomial bound: one normal form `(s + c)^c`. -/
def PolyBdd {α : Type} (sz : α → ℕ) (f : α → ℕ) : Prop := ∃ c : ℕ, ∀ a, f a ≤ (sz a + c) ^ c

namespace PolyBdd
variable {α : Type} {sz : α → ℕ} {f g : α → ℕ}

theorem of_pow (c d : ℕ) (h : ∀ a, f a ≤ (sz a + c) ^ d) : PolyBdd sz f := by
  refine ⟨max c d, fun a => (h a).trans ?_⟩
  rcases Nat.eq_zero_or_pos (max c d) with h0 | h0
  · have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    subst hc; subst hd; simp
  · calc (sz a + c) ^ d ≤ (sz a + max c d) ^ d := Nat.pow_le_pow_left (by omega) d
      _ ≤ (sz a + max c d) ^ (max c d) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)

theorem const (k : ℕ) : PolyBdd sz fun _ => k :=
  of_pow k 1 fun a => by simp

theorem self : PolyBdd sz sz := of_pow 0 1 fun a => by simp

theorem of_le (h : ∀ a, f a ≤ g a) (hg : PolyBdd sz g) : PolyBdd sz f := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun a => (h a).trans (hc a)⟩

theorem add (hf : PolyBdd sz f) (hg : PolyBdd sz g) : PolyBdd sz fun a => f a + g a := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine of_pow (max c d + 2) (max c d + 3) fun a => ?_
  set e := max c d + 2 with he
  have h1 : (sz a + c) ^ c ≤ (sz a + e) ^ e :=
    calc (sz a + c) ^ c ≤ (sz a + e) ^ c := Nat.pow_le_pow_left (by omega) c
      _ ≤ (sz a + e) ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (sz a + d) ^ d ≤ (sz a + e) ^ e :=
    calc (sz a + d) ^ d ≤ (sz a + e) ^ d := Nat.pow_le_pow_left (by omega) d
      _ ≤ (sz a + e) ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (sz a + e) ^ (max c d + 3) = (sz a + e) ^ e * (sz a + e) := by
    rw [he, pow_succ]
  have h4 : 2 * (sz a + e) ^ e ≤ (sz a + e) ^ e * (sz a + e) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have := hc a; have := hd a
  rw [h3]; omega

theorem mul (hf : PolyBdd sz f) (hg : PolyBdd sz g) : PolyBdd sz fun a => f a * g a := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine of_pow (max c d) (c + d) fun a => ?_
  have h1 : (sz a + c) ^ c ≤ (sz a + max c d) ^ c := Nat.pow_le_pow_left (by omega) c
  have h2 : (sz a + d) ^ d ≤ (sz a + max c d) ^ d := Nat.pow_le_pow_left (by omega) d
  calc f a * g a ≤ (sz a + max c d) ^ c * (sz a + max c d) ^ d :=
        Nat.mul_le_mul ((hc a).trans h1) ((hd a).trans h2)
    _ = (sz a + max c d) ^ (c + d) := (pow_add _ _ _).symm

/-- Composition with a bound given in normal form. -/
theorem comp {β : Type} {sz' : β → ℕ} {F : β → ℕ} {G : α → β}
    (hF : PolyBdd sz' F) (hG : PolyBdd sz fun a => sz' (G a)) :
    PolyBdd sz fun a => F (G a) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine of_pow (c + d + 2) ((d + 2) * c) fun a => ?_
  set e := c + d + 2 with he
  have h1 : (sz a + d) ^ d ≤ (sz a + e) ^ (d + 1) :=
    calc (sz a + d) ^ d ≤ (sz a + e) ^ d := Nat.pow_le_pow_left (by omega) d
      _ ≤ (sz a + e) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : c ≤ (sz a + e) ^ (d + 1) :=
    calc c ≤ sz a + e := by omega
      _ = (sz a + e) ^ 1 := (pow_one _).symm
      _ ≤ (sz a + e) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (sz a + e) ^ (d + 2) = (sz a + e) ^ (d + 1) * (sz a + e) := by rw [pow_succ]
  have h4 : 2 * (sz a + e) ^ (d + 1) ≤ (sz a + e) ^ (d + 1) * (sz a + e) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h5 : sz' (G a) + c ≤ (sz a + e) ^ (d + 2) := by
    have hd' : sz' (G a) ≤ (sz a + d) ^ d := hd a
    omega
  calc F (G a) ≤ (sz' (G a) + c) ^ c := hc (G a)
    _ ≤ ((sz a + e) ^ (d + 2)) ^ c := Nat.pow_le_pow_left h5 c
    _ = (sz a + e) ^ ((d + 2) * c) := (pow_mul _ _ _).symm

end PolyBdd

/-! ## 3. The metatheorem: polynomial output size -/

/-- **Metatheorem 1.**  Every `PT` function has polynomially bounded output size. -/
theorem PT.size_le {f : D → D} (hf : PT f) : PolyBdd D.size fun x => (f x).size := by
  induction hf with
  | id => exact PolyBdd.self
  | const d => exact PolyBdd.const _
  | fst => exact PolyBdd.of_le D.size_fst_le PolyBdd.self
  | snd => exact PolyBdd.of_le D.size_snd_le PolyBdd.self
  | pair _ _ ihf ihg =>
    have := (ihf.add ihg).add (PolyBdd.const 1)
    exact PolyBdd.of_le (fun x => by simp [D.size]) this
  | comp _ _ ihf ihg => exact ihf.comp ihg
  | add =>
    refine PolyBdd.of_pow 2 1 fun x => ?_
    have h1 := size_add_le' x.fst.toNat x.snd.toNat
    have h2 := D.size_toNat_le x.fst
    have h3 := D.size_toNat_le x.snd
    have h4 := D.size_fst_le x
    have h5 := D.size_snd_le x
    simp only [D.size, pow_one]
    have : max (Nat.size x.fst.toNat) (Nat.size x.snd.toNat) ≤ x.size := max_le (by omega) (by omega)
    omega
  | sub =>
    refine PolyBdd.of_pow 1 1 fun x => ?_
    have h1 : Nat.size (x.fst.toNat - x.snd.toNat) ≤ Nat.size x.fst.toNat :=
      Nat.size_le_size (Nat.sub_le _ _)
    have h2 := D.size_toNat_le x.fst
    have h4 := D.size_fst_le x
    simp only [D.size, pow_one]
    omega
  | mul =>
    refine PolyBdd.of_pow 2 1 fun x => ?_
    have h1 := size_mul_le' x.fst.toNat x.snd.toNat
    have h2 := D.size_toNat_le x.fst
    have h3 := D.size_toNat_le x.snd
    have h4 : x.fst.size + x.snd.size ≤ x.size + 1 := by
      cases x with
      | n a => simp [D.fst, D.snd, D.size]
      | p a b => simp [D.fst, D.snd, D.size]; omega
    simp only [D.size, pow_one]
    omega
  | div =>
    refine PolyBdd.of_pow 1 1 fun x => ?_
    have h1 : Nat.size (x.fst.toNat / x.snd.toNat) ≤ Nat.size x.fst.toNat :=
      Nat.size_le_size (Nat.div_le_self _ _)
    have h2 := D.size_toNat_le x.fst
    have h4 := D.size_fst_le x
    simp only [D.size, pow_one]
    omega
  | sz =>
    refine PolyBdd.of_pow 1 1 fun x => ?_
    have := size_le_self' x.size
    simp only [D.size, pow_one]
    omega
  | isPair =>
    refine PolyBdd.of_pow 1 1 fun x => ?_
    cases x <;> simp [D.isPairD, D.size, Nat.size]
  | cond _ _ _ ihc ihf ihg =>
    have := ihf.add ihg
    refine PolyBdd.of_le (fun x => ?_) this
    show (if _ then _ else _ : D).size ≤ _
    split_ifs
    · omega
    · omega
  | @mapP f _ ihf =>
    obtain ⟨c, hc⟩ := ihf
    have key : ∀ x : D, (D.ofList (x.snd.toList.map fun e => f (D.p x.fst e))).size ≤
        x.size * ((x.size + c) ^ c + 1) + 1 := by
      intro x
      refine (D.size_ofList_le _ ((x.size + c) ^ c) ?_).trans ?_
      · intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        refine (hc _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ c) c)
        have h1 := D.size_le_of_mem_toList he'
        cases x with
        | n a => simp [D.snd, D.toList] at he'
        | p a b =>
          simp only [D.fst, D.snd, D.size] at h1 ⊢
          omega
      · simp only [List.length_map]
        have h1 := D.length_toList_le x.snd
        have h2 := D.size_snd_le x
        have : x.snd.toList.length * ((x.size + c) ^ c + 1) ≤ x.size * ((x.size + c) ^ c + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have hP : PolyBdd D.size fun x => (x.size + c) ^ c := ⟨c, fun _ => le_rfl⟩
    exact PolyBdd.of_le key ((PolyBdd.self.mul (hP.add (PolyBdd.const 1))).add (PolyBdd.const 1))
  | sumL =>
    refine PolyBdd.of_pow 1 2 fun x => ?_
    have h1 := size_sum_le' (x.toList.map D.toNat)
    have h2 : ((x.toList.map D.toNat).map Nat.size).sum ≤ x.size := by
      have : ((x.toList.map D.toNat).map Nat.size).sum ≤ (x.toList.map D.size).sum := by
        rw [List.map_map]
        exact List.sum_le_sum (fun e _ => D.size_toNat_le e)
      exact this.trans (D.sum_size_toList_le x)
    have h3 := D.length_toList_le x
    simp only [List.length_map] at h1
    simp only [D.size]
    nlinarith
  | prodL =>
    refine PolyBdd.of_pow 2 1 fun x => ?_
    have h1 := size_prod_le' (x.toList.map D.toNat)
    have h2 : ((x.toList.map D.toNat).map Nat.size).sum ≤ x.size := by
      have : ((x.toList.map D.toNat).map Nat.size).sum ≤ (x.toList.map D.size).sum := by
        rw [List.map_map]
        exact List.sum_le_sum (fun e _ => D.size_toNat_le e)
      exact this.trans (D.sum_size_toList_le x)
    simp only [D.size, pow_one]
    omega
  | joinL =>
    refine PolyBdd.of_pow 1 2 fun x => ?_
    rw [D.size_ofList]
    have hS : ∀ l : List (List D), ∀ (hl : ∀ e ∈ l, e ∈ x.toList.map D.toList), True := fun _ _ => trivial
    -- Σ over the flattened list of sizes ≤ Σ_e e.size ≤ x.size
    have key : ∀ l : List D, ((l.map D.toList).flatten.map D.size).sum ≤ (l.map D.size).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons]
        have := D.sum_size_toList_le a
        omega
    have h1 := key x.toList
    have h2 := D.sum_size_toList_le x
    have h3 : ∀ l : List D, l.length ≤ (l.map D.size).sum := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        have := D.size_pos a
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have h4 := h3 ((x.toList.map D.toList).flatten)
    have h5 : ((x.toList.map D.toList).flatten.map D.size).sum = ((x.toList.map D.toList).flatten.map D.size).sum := rfl
    have h6 : ((x.toList.map D.toList).flatten).length ≤ ((x.toList.map D.toList).flatten.map D.size).sum := h4
    nlinarith
  | enumL =>
    refine PolyBdd.of_pow 2 2 fun x => ?_
    -- size of enumAux
    have key : ∀ (l : List D) (i : ℕ), (D.ofList (D.enumAux i l)).size ≤
        (l.map D.size).sum + l.length * (i + l.length + 3) + 1 := by
      intro l
      induction l with
      | nil => intro i; simp [D.enumAux, D.ofList, D.size]
      | cons d l ih =>
        intro i
        have := ih (i + 1)
        have hs := size_le_self' i
        simp only [D.enumAux, D.ofList, D.size, List.map_cons, List.sum_cons, List.length_cons]
        have e1 : (l.length + 1) * (i + (l.length + 1) + 3) =
            l.length * (i + 1 + l.length + 3) + (i + l.length + 4) + 0 := by ring
        nlinarith
    have h1 := key x.toList 0
    have h2 := D.sum_size_toList_le x
    have h3 := D.length_toList_le x
    have : x.toList.length * (0 + x.toList.length + 3) ≤ x.size * (x.size + 3) :=
      Nat.mul_le_mul h3 (by omega)
    nlinarith
  | iter c _ _ _ _ _ _ =>
    refine PolyBdd.of_pow (c + 1) (c + 1) fun x => ?_
    unfold iterC
    simp only
    have hB : ∀ (k : ℕ) (s : D) (hs : s.size ≤ (x.size + c) ^ c + 1) (F : D → D),
        (∀ y, (F y).size ≤ (x.size + c) ^ c + 1) → ((F)^[k] s).size ≤ (x.size + c) ^ c + 1 := by
      intro k s hs F hF
      cases k with
      | zero => simpa using hs
      | succ k => rw [Function.iterate_succ_apply']; exact hF _
    have hle : (x.size + c) ^ c + 1 ≤ (x.size + (c + 1)) ^ (c + 1) := by
      have h1 : (x.size + c) ^ c ≤ (x.size + (c + 1)) ^ c := Nat.pow_le_pow_left (by omega) c
      have h2 : 1 ≤ (x.size + (c + 1)) ^ c := Nat.one_le_pow _ _ (by omega)
      have h3 : (x.size + (c + 1)) ^ (c + 1) = (x.size + (c + 1)) ^ c * (x.size + (c + 1)) := pow_succ _ _
      have h4 : (x.size + (c + 1)) ^ c * 2 ≤ (x.size + (c + 1)) ^ c * (x.size + (c + 1)) :=
        Nat.mul_le_mul_left _ (by have := D.size_pos x; omega)
      omega
    refine le_trans (hB _ _ (D.size_clip_le _ _) _ (fun y => D.size_clip_le _ _)) hle

/-! ## 4. The typed layer -/

/-- Injective encodings into `D`.  `psize a` is the size of the encoding; it is within a constant
factor of any standard bit encoding of `a`. -/
class Enc (α : Type) where
  enc : α → D
  inj : Function.Injective enc

export Enc (enc)

instance : Enc ℕ := ⟨D.n, fun _ _ h => by injection h⟩
instance : Enc Bool :=
  ⟨fun b => D.n (if b then 1 else 0), by intro a b h; cases a <;> cases b <;> simp_all⟩
instance : Enc Unit := ⟨fun _ => D.n 0, fun _ _ _ => rfl⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) :=
  ⟨fun x => D.p (enc x.1) (enc x.2), by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [D.p.injEq] at h
    exact Prod.ext (Enc.inj h.1) (Enc.inj h.2)⟩

/-- Encoding of lists: right-nested pairs ending in `n 0`. -/
def encList {α : Type} [Enc α] : List α → D
  | []     => D.n 0
  | a :: l => D.p (enc a) (encList l)

theorem encList_inj {α : Type} [Enc α] : Function.Injective (encList : List α → D) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h; cases l₂ <;> simp_all [encList]
  | cons a l ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encList] at h
    | cons b m =>
      simp only [encList, D.p.injEq] at h
      rw [Enc.inj h.1, ih h.2]

instance {α : Type} [Enc α] : Enc (List α) := ⟨encList, encList_inj⟩

/-- Size of the encoding of a value. -/
def psize {α : Type} [Enc α] (a : α) : ℕ := (enc a).size

@[simp] theorem enc_nat (n : ℕ) : enc n = D.n n := rfl
@[simp] theorem enc_prod {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    enc (a, b) = D.p (enc a) (enc b) := rfl
@[simp] theorem enc_nil {α : Type} [Enc α] : enc ([] : List α) = D.n 0 := rfl
@[simp] theorem enc_cons {α : Type} [Enc α] (a : α) (l : List α) :
    enc (a :: l) = D.p (enc a) (enc l) := rfl
@[simp] theorem enc_true : enc true = D.n 1 := rfl
@[simp] theorem enc_false : enc false = D.n 0 := rfl
@[simp] theorem enc_unit (u : Unit) : enc u = D.n 0 := rfl

theorem toList_enc {α : Type} [Enc α] (l : List α) : (enc l).toList = l.map enc := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [D.toList, ih]

theorem ofList_map_enc {α : Type} [Enc α] (l : List α) : D.ofList (l.map enc) = enc l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [D.ofList, ih]

theorem psize_list_le {α : Type} [Enc α] (l : List α) (M : ℕ) (h : ∀ a ∈ l, psize a ≤ M) :
    psize l ≤ l.length * (M + 1) + 1 := by
  unfold psize
  rw [← ofList_map_enc]
  have := D.size_ofList_le (l.map enc) M (by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact h a ha)
  simpa using this

/-- `f` is polynomial-time: realised on encodings by a `PT` function.  `PTime` is a predicate on
mathematical functions: `f` itself may be noncomputable; only the realiser is syntax. -/
def PTime {α β : Type} [Enc α] [Enc β] (f : α → β) : Prop :=
  ∃ F : D → D, PT F ∧ ∀ a, F (enc a) = enc (f a)

section Library
variable {α β γ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc σ]

/-! ### 4a. structural closure -/

theorem PTime.psize_le {f : α → β} (hf : PTime f) : PolyBdd psize fun a => psize (f a) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨c, hc⟩ := hF.size_le
  refine ⟨c, fun a => ?_⟩
  have h := hc (enc a)
  simp only at h
  rw [hFe] at h
  exact h

theorem PTime.of_eq {f g : α → β} (hf : PTime f) (h : ∀ a, f a = g a) : PTime g := by
  have : f = g := funext h
  exact this ▸ hf

theorem PTime.id' : PTime (fun a : α => a) := ⟨_, PT.id, fun _ => rfl⟩

theorem PTime.const' (b : β) : PTime (fun _ : α => b) := ⟨_, PT.const (enc b), fun _ => rfl⟩

theorem PTime.fst' : PTime (fun x : α × β => x.1) := ⟨_, PT.fst, fun _ => rfl⟩

theorem PTime.snd' : PTime (fun x : α × β => x.2) := ⟨_, PT.snd, fun _ => rfl⟩

theorem PTime.pair' {f : α → β} {g : α → γ} (hf : PTime f) (hg : PTime g) :
    PTime fun a => (f a, g a) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨_, PT.pair hF hG, fun a => by simp [hFe, hGe]⟩

theorem PTime.comp' {f : β → γ} {g : α → β} (hf : PTime f) (hg : PTime g) :
    PTime fun a => f (g a) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨_, PT.comp hF hG, fun a => by simp [hFe, hGe]⟩

theorem PTime.ite' {c : α → Bool} {f g : α → β} (hc : PTime c) (hf : PTime f) (hg : PTime g) :
    PTime fun a => if c a then f a else g a := by
  obtain ⟨C, hC, hCe⟩ := hc
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  refine ⟨_, PT.cond hC hF hG, fun a => ?_⟩
  by_cases h : c a = true
  · simp [hCe, h, hFe]
  · have h' : c a = false := by simpa using h
    simp [hCe, h', hGe]

/-! ### 4b. arithmetic and Booleans -/

theorem PTime.nat_add : PTime (fun x : ℕ × ℕ => x.1 + x.2) := ⟨_, PT.add, fun _ => rfl⟩
theorem PTime.nat_sub : PTime (fun x : ℕ × ℕ => x.1 - x.2) := ⟨_, PT.sub, fun _ => rfl⟩
theorem PTime.nat_mul : PTime (fun x : ℕ × ℕ => x.1 * x.2) := ⟨_, PT.mul, fun _ => rfl⟩
theorem PTime.nat_div : PTime (fun x : ℕ × ℕ => x.1 / x.2) := ⟨_, PT.div, fun _ => rfl⟩

theorem PTime.add' {f g : α → ℕ} (hf : PTime f) (hg : PTime g) : PTime fun a => f a + g a :=
  PTime.nat_add.comp' (hf.pair' hg)
theorem PTime.sub' {f g : α → ℕ} (hf : PTime f) (hg : PTime g) : PTime fun a => f a - g a :=
  PTime.nat_sub.comp' (hf.pair' hg)
theorem PTime.mul' {f g : α → ℕ} (hf : PTime f) (hg : PTime g) : PTime fun a => f a * g a :=
  PTime.nat_mul.comp' (hf.pair' hg)
theorem PTime.div' {f g : α → ℕ} (hf : PTime f) (hg : PTime g) : PTime fun a => f a / g a :=
  PTime.nat_div.comp' (hf.pair' hg)

theorem PTime.mod' {f g : α → ℕ} (hf : PTime f) (hg : PTime g) : PTime fun a => f a % g a :=
  (hf.sub' (hg.mul' (hf.div' hg))).of_eq fun a => by
    have := Nat.mod_add_div (f a) (g a)
    omega

theorem PTime.nat_ble : PTime (fun x : ℕ × ℕ => decide (x.1 ≤ x.2)) :=
  ⟨_, PT.comp PT.sub (PT.pair (PT.const (D.n 1)) PT.sub), fun x => by
    obtain ⟨a, b⟩ := x
    by_cases h : a ≤ b
    · have : a - b = 0 := by omega
      simp [D.fst, D.snd, D.toNat, h, this]
    · have : 1 - (a - b) = 0 := by omega
      simp [D.fst, D.snd, D.toNat, h, this]⟩

theorem PTime.bool_and : PTime (fun x : Bool × Bool => x.1 && x.2) :=
  ⟨_, PT.mul, fun x => by
    obtain ⟨a, b⟩ := x
    cases a <;> cases b <;> simp [D.fst, D.snd, D.toNat]⟩

theorem PTime.bool_not : PTime (fun x : Bool => !x) :=
  ⟨_, PT.comp PT.sub (PT.pair (PT.const (D.n 1)) PT.id), fun x => by
    cases x <;> simp [D.fst, D.snd, D.toNat]⟩

theorem PTime.bool_or : PTime (fun x : Bool × Bool => x.1 || x.2) :=
  ((PTime.bool_not.comp' (PTime.bool_and.comp'
    ((PTime.bool_not.comp' PTime.fst').pair' (PTime.bool_not.comp' PTime.snd'))))).of_eq fun x => by
    obtain ⟨a, b⟩ := x
    cases a <;> cases b <;> rfl

theorem PTime.ble' {f g : α → ℕ} (hf : PTime f) (hg : PTime g) :
    PTime fun a => decide (f a ≤ g a) :=
  PTime.nat_ble.comp' (hf.pair' hg)

theorem PTime.beq' {f g : α → ℕ} (hf : PTime f) (hg : PTime g) :
    PTime fun a => decide (f a = g a) :=
  (PTime.bool_and.comp' ((hf.ble' hg).pair' (hg.ble' hf))).of_eq fun a => by
    simp [Nat.le_antisymm_iff]

theorem PTime.and' {f g : α → Bool} (hf : PTime f) (hg : PTime g) :
    PTime fun a => f a && g a :=
  PTime.bool_and.comp' (hf.pair' hg)

theorem PTime.or' {f g : α → Bool} (hf : PTime f) (hg : PTime g) :
    PTime fun a => f a || g a :=
  PTime.bool_or.comp' (hf.pair' hg)

theorem PTime.not' {f : α → Bool} (hf : PTime f) : PTime fun a => !f a :=
  PTime.bool_not.comp' hf

theorem PTime.nat_size : PTime (fun x : ℕ => Nat.size x) :=
  ⟨_, PT.comp PT.sub (PT.pair PT.sz (PT.const (D.n 1))), fun x => by
    simp [D.fst, D.snd, D.toNat, D.size]⟩

/-- `Bool` and `ℕ` share the encoding of `0` and `1`. -/
theorem PTime.b2n : PTime (fun b : Bool => if b then 1 else 0) :=
  ⟨_, PT.id, fun b => by cases b <;> rfl⟩

/-! ### 4c. the five list primitives -/

theorem PTime.list_map {f : α × β → γ} (hf : PTime f) :
    PTime (fun x : α × List β => x.2.map fun b => f (x.1, b)) := by
  obtain ⟨F, hF, hFe⟩ := hf
  refine ⟨_, PT.mapP hF, fun x => ?_⟩
  obtain ⟨a, l⟩ := x
  simp only [enc_prod]
  show D.ofList ((enc l).toList.map fun e => F (D.p (enc a) e)) = _
  rw [toList_enc, List.map_map, ← ofList_map_enc]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  simp [Function.comp, ← hFe]

theorem PTime.list_sum : PTime (fun l : List ℕ => l.sum) := by
  refine ⟨_, PT.sumL, fun l => ?_⟩
  show D.n (((enc l).toList).map D.toNat).sum = _
  rw [toList_enc, List.map_map]
  simp [Function.comp_def, D.toNat]

theorem PTime.list_prod : PTime (fun l : List ℕ => l.prod) := by
  refine ⟨_, PT.prodL, fun l => ?_⟩
  show D.n (((enc l).toList).map D.toNat).prod = _
  rw [toList_enc, List.map_map]
  simp [Function.comp_def, D.toNat]

theorem PTime.list_flatten : PTime (fun l : List (List α) => l.flatten) := by
  refine ⟨_, PT.joinL, fun l => ?_⟩
  show D.ofList (((enc l).toList).map D.toList).flatten = _
  rw [toList_enc, List.map_map, ← ofList_map_enc, List.map_flatten]
  congr 2
  apply List.map_congr_left
  intro m _
  simp [Function.comp, toList_enc]

theorem enumAux_enc (l : List α) (i : ℕ) :
    D.enumAux i (l.map enc) = ((List.range' i l.length).zip l).map enc := by
  induction l generalizing i with
  | nil => simp [D.enumAux]
  | cons a l ih =>
    simp only [List.map_cons, D.enumAux, ih, List.length_cons, List.range'_succ, List.zip_cons_cons,
      enc_prod, enc_nat]

theorem PTime.list_enum : PTime (fun l : List α => (List.range l.length).zip l) := by
  refine ⟨_, PT.enumL, fun l => ?_⟩
  show D.ofList (D.enumAux 0 (enc l).toList) = enc ((List.range l.length).zip l)
  rw [toList_enc, enumAux_enc, ofList_map_enc, List.range_eq_range']

/-! ### 4d. derived list operations -/

theorem PTime.list_map1 {f : β → γ} (hf : PTime f) : PTime (fun l : List β => l.map f) := by
  have h := PTime.list_map (f := fun x : Unit × β => f x.2) (hf.comp' PTime.snd')
  exact (h.comp' ((PTime.const' ()).pair' PTime.id')).of_eq fun l => by simp

theorem PTime.cons' : PTime (fun x : β × List β => x.1 :: x.2) := ⟨_, PT.id, fun _ => rfl⟩

theorem PTime.singleton : PTime (fun b : β => [b]) :=
  (PTime.cons'.comp' (PTime.id'.pair' (PTime.const' ([] : List β))))

theorem PTime.list_length : PTime (fun l : List α => l.length) :=
  (PTime.list_sum.comp' (PTime.list_map1 (f := fun _ : α => 1) (PTime.const' 1))).of_eq fun l => by
    simp

theorem PTime.list_range_length : PTime (fun l : List α => List.range l.length) :=
  (PTime.list_map1 (PTime.fst' (α := ℕ) (β := α)) |>.comp' PTime.list_enum).of_eq fun l => by
    simp [List.map_fst_zip]

theorem PTime.list_flatMap {f : α × β → List γ} (hf : PTime f) :
    PTime (fun x : α × List β => x.2.flatMap fun b => f (x.1, b)) :=
  (PTime.list_flatten.comp' (PTime.list_map hf)).of_eq fun x => by
    simp [List.flatMap]

theorem PTime.list_filter {c : α × β → Bool} (hc : PTime c) :
    PTime (fun x : α × List β => x.2.filter fun b => c (x.1, b)) := by
  have h1 : PTime (fun y : α × β => if c y then [y.2] else []) :=
    PTime.ite' hc (PTime.singleton.comp' PTime.snd') (PTime.const' [])
  refine (PTime.list_flatMap h1).of_eq fun x => ?_
  obtain ⟨a, l⟩ := x
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.filter_cons] at ih ⊢
    by_cases h : c (a, b) = true <;> simp [h, ih]

theorem sum_map_ite (l : List β) (c : β → Bool) :
    (l.map fun b => if c b then 1 else 0).sum = l.countP c := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : c b = true <;> simp [h, ih] <;> omega

theorem PTime.list_count {c : α × β → Bool} (hc : PTime c) :
    PTime (fun x : α × List β => (x.2.filter fun b => c (x.1, b)).length) :=
  (PTime.list_sum.comp' ((PTime.list_map (f := fun y : α × β => if c y then 1 else 0)
      (PTime.b2n.comp' hc)))).of_eq fun x => by
    simp [sum_map_ite, List.countP_eq_length_filter]

theorem decide_countP_eq_all (l : List β) (c : β → Bool) :
    decide (l.countP c = l.length) = l.all c := by
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff, List.countP_eq_length, List.all_eq_true]

theorem not_decide_countP_eq_any (l : List β) (c : β → Bool) :
    (!decide (l.countP c = 0)) = l.any c := by
  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.countP_eq_zero]
  simp

theorem PTime.list_all {c : α × β → Bool} (hc : PTime c) :
    PTime (fun x : α × List β => x.2.all fun b => c (x.1, b)) :=
  ((PTime.list_count hc).beq' (PTime.list_length.comp' PTime.snd')).of_eq fun x => by
    obtain ⟨a, l⟩ := x
    show decide ((l.filter fun b => c (a, b)).length = l.length) = l.all fun b => c (a, b)
    rw [← List.countP_eq_length_filter]
    exact decide_countP_eq_all _ _

theorem PTime.list_any {c : α × β → Bool} (hc : PTime c) :
    PTime (fun x : α × List β => x.2.any fun b => c (x.1, b)) :=
  (((PTime.list_count hc).beq' (PTime.const' 0)).not').of_eq fun x => by
    obtain ⟨a, l⟩ := x
    show (!decide ((l.filter fun b => c (a, b)).length = 0)) = l.any fun b => c (a, b)
    rw [← List.countP_eq_length_filter]
    exact not_decide_countP_eq_any _ _

theorem PTime.list_elem : PTime (fun x : ℕ × List ℕ => decide (x.1 ∈ x.2)) :=
  (PTime.list_any (c := fun y : ℕ × ℕ => decide (y.1 = y.2))
    (PTime.beq' PTime.fst' PTime.snd')).of_eq fun x => by
    obtain ⟨a, l⟩ := x
    apply Bool.eq_iff_iff.2
    simp [List.any_eq_true]

theorem PTime.list_append : PTime (fun x : List α × List α => x.1 ++ x.2) :=
  (PTime.list_flatten.comp' (PTime.cons'.comp' (PTime.fst'.pair'
    (PTime.cons'.comp' (PTime.snd'.pair' (PTime.const' ([] : List (List α)))))))).of_eq fun x => by
    simp

/-! ### 4e. counts bounded by sizes of computed values, and the clipped iteration -/

theorem PolyBdd.of_le_psize {n : α → ℕ} {f : α → β} (hf : PTime f) (d : ℕ)
    (h : ∀ a, n a ≤ psize (f a) + d) : PolyBdd psize n :=
  PolyBdd.of_le h (hf.psize_le.add (PolyBdd.const d))

/-- Iteration with an invariant bound on the reachable states: the clock and the clipping of the
constructor `PT.iter` are removed.  Proof: choose `c` so that `(psize a + c)^c` dominates `cnt a`
and the state bound; then the clip is the identity on every reachable state. -/
theorem PTime.iterate {g : α → σ} {h : α × σ → σ} {cnt : α → ℕ}
    (hg : PTime g) (hh : PTime h) (hc : PTime cnt) (hcnt : PolyBdd psize cnt)
    (hst : ∃ B : α → ℕ, PolyBdd psize B ∧
      ∀ a, ∀ i ≤ cnt a, psize ((fun s => h (a, s))^[i] (g a)) ≤ B a) :
    PTime fun a => (fun s => h (a, s))^[cnt a] (g a) := by
  obtain ⟨G, hG, hGe⟩ := hg
  obtain ⟨H, hH, hHe⟩ := hh
  obtain ⟨C, hC, hCe⟩ := hc
  obtain ⟨B, hBp, hst⟩ := hst
  obtain ⟨c, hcb⟩ := hcnt.add hBp
  refine ⟨iterC c G H C, PT.iter c hG hH hC, fun a => ?_⟩
  have hcnt_le : cnt a ≤ ((enc a).size + c) ^ c := le_trans (Nat.le_add_right _ _) (hcb a)
  have hB_le : B a ≤ ((enc a).size + c) ^ c := le_trans (Nat.le_add_left _ _) (hcb a)
  have key : ∀ i ≤ cnt a,
      (fun s => D.clip (((enc a).size + c) ^ c) (H (D.p (enc a) s)))^[i]
        (D.clip (((enc a).size + c) ^ c) (G (enc a))) = enc ((fun s => h (a, s))^[i] (g a)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Function.iterate_zero, id]
      rw [hGe]
      refine D.clip_of_le (le_trans ?_ hB_le)
      simpa using hst a 0 (Nat.zero_le _)
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have e := hHe (a, (fun s => h (a, s))^[i] (g a))
      simp only [enc_prod] at e
      rw [e]
      refine D.clip_of_le (le_trans ?_ hB_le)
      have := hst a (i + 1) hi
      rw [Function.iterate_succ_apply'] at this
      exact this
  show (fun s => D.clip _ (H (D.p (enc a) s)))^[min (C (enc a)).toNat (((enc a).size + c) ^ c)]
      (D.clip _ (G (enc a))) = _
  rw [hCe]
  simp only [D.toNat]
  rw [min_eq_left hcnt_le]
  exact key _ le_rfl

theorem range_iter (F : List ℕ → List ℕ) (hF : ∀ s, F s = s ++ [s.length]) (k : ℕ) :
    F^[k] [] = List.range k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hF]; simp [List.range_succ]

/-- `List.range n` for a polynomially bounded VALUE `n`. -/
theorem PTime.list_range {n : α → ℕ} (hn : PTime n) (hb : PolyBdd psize n) :
    PTime fun a => List.range (n a) := by
  have hstep : PTime (fun x : α × List ℕ => x.2 ++ [x.2.length]) :=
    PTime.list_append.comp' (PTime.snd'.pair'
      (PTime.singleton.comp' (PTime.list_length.comp' PTime.snd')))
  have := PTime.iterate (g := fun _ : α => ([] : List ℕ))
    (h := fun x : α × List ℕ => x.2 ++ [x.2.length]) (cnt := n)
    (PTime.const' []) hstep hn hb ⟨fun a => n a * (n a + 1) + 1,
      (hb.mul (hb.add (PolyBdd.const 1))).add (PolyBdd.const 1), ?_⟩
  · exact this.of_eq fun a => range_iter _ (fun s => rfl) _
  · intro a i hi
    rw [range_iter _ (fun s => rfl)]
    show psize (List.range i) ≤ n a * (n a + 1) + 1
    have h1 := psize_list_le (List.range i) i (by
      intro e he
      have := List.mem_range.1 he
      have := size_le_self' e
      show Nat.size e + 1 ≤ i
      omega)
    simp only [List.length_range] at h1
    refine h1.trans ?_
    have := Nat.mul_le_mul hi (Nat.add_le_add_right hi 1)
    omega

theorem size_pow_le' (b j : ℕ) : Nat.size (b ^ j) ≤ j * Nat.size b + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := size_mul_le' (b ^ j) b
    rw [pow_succ]
    nlinarith

/-- `[b^0, b^1, …, b^k]`. -/
def powList (b k : ℕ) : List ℕ := (List.range (k + 1)).map (b ^ ·)

theorem pow_iter (B : ℕ) (F : List ℕ × ℕ → List ℕ × ℕ)
    (hF : ∀ s, F s = (s.1 ++ [s.2 * B], s.2 * B)) (i : ℕ) :
    F^[i] ([1], 1) = (powList B i, B ^ i) := by
  induction i with
  | zero => simp [powList]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, hF]
    simp [powList, List.range_succ, pow_succ]

theorem PTime.powList {b k : α → ℕ} (hb : PTime b) (hk : PTime k) (hkb : PolyBdd psize k) :
    PTime fun a => LonelyCx.powList (b a) (k a) := by
  have hcur : PTime (fun x : α × (List ℕ × ℕ) => x.2.2 * b x.1) :=
    (PTime.snd'.comp' PTime.snd').mul' (hb.comp' PTime.fst')
  have hstep : PTime (fun x : α × (List ℕ × ℕ) => (x.2.1 ++ [x.2.2 * b x.1], x.2.2 * b x.1)) :=
    (PTime.list_append.comp' ((PTime.fst'.comp' PTime.snd').pair'
      (PTime.singleton.comp' hcur))).pair' hcur
  have hsb : PolyBdd psize fun a => Nat.size (b a) :=
    PolyBdd.of_le (fun a => by show Nat.size (b a) ≤ Nat.size (b a) + 1; omega) hb.psize_le
  have hBd : PolyBdd psize fun a => (k a + 1) * (k a * Nat.size (b a) + 3) + k a * Nat.size (b a) + 5 :=
    (((hkb.add (PolyBdd.const 1)).mul ((hkb.mul hsb).add (PolyBdd.const 3))).add
      (hkb.mul hsb)).add (PolyBdd.const 5)
  have := PTime.iterate (g := fun _ : α => ([1], 1))
    (h := fun x : α × (List ℕ × ℕ) => (x.2.1 ++ [x.2.2 * b x.1], x.2.2 * b x.1)) (cnt := k)
    (PTime.const' _) hstep hk hkb ⟨_, hBd, ?_⟩
  · refine (PTime.fst'.comp' this).of_eq fun a => ?_
    rw [pow_iter (b a) _ (fun s => rfl)]
  · intro a i hi
    rw [pow_iter (b a) _ (fun s => rfl)]
    set sb := Nat.size (b a) with hsb'
    have hel : ∀ e ∈ LonelyCx.powList (b a) i, psize e ≤ i * sb + 2 := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      have hj' := List.mem_range.1 hj
      have h1 : Nat.size (b a ^ j) ≤ j * sb + 1 := size_pow_le' (b a) j
      have h2 : j * sb ≤ i * sb := Nat.mul_le_mul_right _ (by omega)
      show Nat.size _ + 1 ≤ _
      omega
    have h1 := psize_list_le _ _ hel
    have hlen : (LonelyCx.powList (b a) i).length = i + 1 := by simp [LonelyCx.powList]
    rw [hlen] at h1
    have h2 : Nat.size (b a ^ i) ≤ i * sb + 1 := size_pow_le' (b a) i
    have h3 : (i + 1) * (i * sb + 2 + 1) ≤ (k a + 1) * (k a * sb + 3) :=
      Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul_right sb hi; omega)
    have h4 : i * sb ≤ k a * sb := Nat.mul_le_mul_right _ hi
    show (D.p (enc (LonelyCx.powList (b a) i)) (D.n (b a ^ i))).size ≤
      (k a + 1) * (k a * sb + 3) + k a * sb + 5
    simp only [D.size]
    have h5 : psize (LonelyCx.powList (b a) i) = (enc (LonelyCx.powList (b a) i)).size := rfl
    omega

theorem PTime.nat_pow_bdd {b k : α → ℕ} (hb : PTime b) (hk : PTime k) (hkb : PolyBdd psize k) :
    PTime fun a => b a ^ k a := by
  have hstep : PTime (fun x : α × ℕ => x.2 * b x.1) :=
    PTime.snd'.mul' (hb.comp' PTime.fst')
  have hsb : PolyBdd psize fun a => Nat.size (b a) :=
    PolyBdd.of_le (fun a => by show Nat.size (b a) ≤ Nat.size (b a) + 1; omega) hb.psize_le
  have := PTime.iterate (g := fun _ : α => 1) (h := fun x : α × ℕ => x.2 * b x.1) (cnt := k)
    (PTime.const' _) hstep hk hkb ⟨fun a => k a * Nat.size (b a) + 2,
      (hkb.mul hsb).add (PolyBdd.const 2), ?_⟩
  · refine this.of_eq fun a => ?_
    have : ∀ i, (fun s : ℕ => s * b a)^[i] 1 = b a ^ i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ]
    exact this _
  · intro a i hi
    have e : ∀ i, (fun s : ℕ => (a, s).2 * b (a, s).1)^[i] 1 = b a ^ i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ]
    simp only [] at *
    rw [e]
    have h1 := size_pow_le' (b a) i
    have h4 : i * Nat.size (b a) ≤ k a * Nat.size (b a) := Nat.mul_le_mul_right _ hi
    show Nat.size _ + 1 ≤ _
    omega

end Library

end LonelyCx

#print axioms LonelyCx.PT.size_le
#print axioms LonelyCx.PTime.iterate
#print axioms LonelyCx.PTime.list_range
#print axioms LonelyCx.PTime.powList
#print axioms LonelyCx.PTime.nat_pow_bdd
#print axioms LonelyCx.PTime.list_map
#print axioms LonelyCx.PTime.list_flatten
#print axioms LonelyCx.PTime.list_any
#print axioms LonelyCx.PTime.nat_ble
