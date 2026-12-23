/-
# BSM loops: bounded blocks, loop combinators, and body specifications (Stage II-a, block 2, part 1)

STATUS: stack machine over binary trees; not Turing machines; Turing-machine soundness not formalised.

Imports `CxBSM2` (machine, `Code.Simple` compiler, `compile_blocks`).

What this file does.
* `BL P S T W`: a run of `P` from `S` to `T` of weight at most `W`.  One-instruction lemmas
  (`bl_dup`, `bl_roll`, `bl_drop`, `bl_pair`, `bl_unpair`, ...) whose weight bounds are in terms of the
  total size `ss S` of the stack.
* `loopWith`, `loopL`, `loopZ`: a loop is `[test] ++ body ++ [backward jmp]`; the test either jumps
  forward out of the loop or falls into the body.  `loopL_gen` runs a loop over the spine of a tree
  (exit at a leaf), `loopZ_gen` runs a counter loop (exit at the leaf `n 0`).  Both bound the weight
  by the number of rounds times a uniform per-round bound plus the test and jump.
* `BS P f`: for every `x` and rest-of-stack `r`, `P` turns `x :: r` into `f x :: r` with a weight
  bounded by a polynomial in `x.size`.  `BS.comp`, `BS.pair`, `BS.cond` restate the structural cases of
  block 1 for arbitrary instruction lists (so that they apply to the compiled loop constructors).

What is not done.  Nothing here mentions a Turing machine; weights are a definition.
-/
import LRSpectrumFull.CxBSM2

namespace LonelyCx

/-- The terminal leaf of a tree seen as a list spine. -/
def D.term : D → D
  | D.n a => D.n a
  | D.p _ b => D.term b

namespace BSM

/-! ## 1. Bounded blocks and one-instruction lemmas -/

/-- Total size of the values on a stack. -/
def ss (S : List D) : ℕ := (S.map D.size).sum

theorem ss_cons (a : D) (S : List D) : ss (a :: S) = a.size + ss S := by simp [ss]

theorem ss_nil : ss ([] : List D) = 0 := rfl

theorem topw_le (k : ℕ) (S : List D) : topw k S ≤ 1 + ss S := by
  unfold topw ss
  have h := List.take_append_drop (k + 1) S
  have : (S.map D.size).sum
      = ((S.take (k + 1)).map D.size).sum + ((S.drop (k + 1)).map D.size).sum := by
    conv_lhs => rw [← h]
    simp
  omega

/-- A run of `P` from `S` to `T` of weight at most `W`. -/
def BL (P : List Instr) (S T : List D) (W : ℕ) : Prop := ∃ w ≤ W, Block P S T w

theorem BL.mono {P : List Instr} {S T : List D} {W W' : ℕ} (h : BL P S T W) (hW : W ≤ W') :
    BL P S T W' := by
  obtain ⟨w, hw, hb⟩ := h
  exact ⟨w, hw.trans hW, hb⟩

theorem BL.append {P Q : List Instr} {S T U : List D} {W1 W2 : ℕ} (h1 : BL P S T W1)
    (h2 : BL Q T U W2) : BL (P ++ Q) S U (W1 + W2) := by
  obtain ⟨w1, hw1, b1⟩ := h1
  obtain ⟨w2, hw2, b2⟩ := h2
  exact ⟨w1 + w2, by omega, b1.append b2⟩

theorem BL.one {i : Instr} {S T : List D} {w W : ℕ} (h : i.eff S = some (T, w, 1)) (hw : w ≤ W) :
    BL [i] S T W := ⟨w, hw, Block.single h⟩

theorem BL.frame {P : List Instr} {S T : List D} {W : ℕ} (h : BL P S T W) (r : List D) :
    BL P (S ++ r) (T ++ r) W := by
  obtain ⟨w, hw, hb⟩ := h
  exact ⟨w, hw, hb.frame r⟩

theorem BL.cast {P : List Instr} {S T T' : List D} {W : ℕ} (h : BL P S T W) (e : T = T') :
    BL P S T' W := e ▸ h

theorem bl_dup (k : ℕ) {S : List D} {v : D} {rest : List D} (h : S.drop k = v :: rest) :
    BL [Instr.dup k] S (v :: S) (topw k S) :=
  BL.one (by simp [Instr.eff, h]) le_rfl

theorem bl_roll (k : ℕ) {S : List D} {v : D} {rest : List D} (h : S.drop k = v :: rest) :
    BL [Instr.roll k] S (v :: (S.take k ++ rest)) (topw k S) :=
  BL.one (by simp [Instr.eff, h]) le_rfl

theorem bl_drop (a : D) (S : List D) : BL [Instr.drop] (a :: S) S (1 + a.size) :=
  BL.one rfl le_rfl

theorem bl_pair (a b : D) (S : List D) : BL [Instr.pair] (a :: b :: S) (D.p a b :: S) 1 :=
  BL.one rfl le_rfl

theorem bl_unpair (a b : D) (S : List D) : BL [Instr.unpair] (D.p a b :: S) (a :: b :: S) 1 :=
  BL.one rfl le_rfl

theorem bl_zero (S : List D) : BL [Instr.zero] S (D.n 0 :: S) 1 := BL.one rfl le_rfl

theorem bl_bit (b : Bool) (a : ℕ) (S : List D) :
    BL [Instr.bit b] (D.n a :: S) (D.n (Nat.bit b a) :: S) 1 := BL.one rfl le_rfl

theorem bl_add (x : D) (S : List D) :
    BL [Instr.add] (x :: S) (D.n (x.fst.toNat + x.snd.toNat) :: S) (x.size + 1) :=
  BL.one rfl le_rfl

theorem bl_sub (x : D) (S : List D) :
    BL [Instr.sub] (x :: S) (D.n (x.fst.toNat - x.snd.toNat) :: S) (x.size + 1) :=
  BL.one rfl le_rfl

theorem bl_mul (x : D) (S : List D) :
    BL [Instr.mul] (x :: S) (D.n (x.fst.toNat * x.snd.toNat) :: S)
      ((x.size + 1) * (x.size + 1)) :=
  BL.one rfl le_rfl

/-! ## 2. Loops -/

/-- A loop: the test instruction `c`, the body, and a backward jump to the test. -/
def loopWith (c : Instr) (B : List Instr) : List Instr :=
  [c] ++ B ++ [Instr.jmp (-((B.length : ℤ) + 1))]

theorem loopWith_length (c : Instr) (B : List Instr) : (loopWith c B).length = B.length + 2 := by
  simp [loopWith]

theorem loopWith_exit {c : Instr} {B : List Instr} {S : List D}
    (hc : c.eff S = some (S, 1, (B.length : ℤ) + 2)) : Block (loopWith c B) S S 1 :=
  Reach.single ⟨c, (B.length : ℤ) + 2, by simp [loopWith], hc, by
    rw [loopWith_length]; push_cast; omega⟩

theorem loopWith_step {c : Instr} {B : List Instr} {S S1 T : List D} {w1 w2 : ℕ}
    (hc : c.eff S = some (S, 1, 1)) (hb : Block B S S1 w1)
    (hl : Block (loopWith c B) S1 T w2) : Block (loopWith c B) S T (1 + w1 + 1 + w2) := by
  have s1 : Step (loopWith c B) 0 S 1 S 1 := ⟨c, 1, by simp [loopWith], hc, by simp⟩
  have s2 : Reach (loopWith c B) (1 + 0) S (1 + B.length) S1 w1 :=
    Reach.embed (Q := loopWith c B) [c] [Instr.jmp (-((B.length : ℤ) + 1))]
      (by simp [loopWith]) hb
  have s3 : Step (loopWith c B) (1 + B.length) S1 0 S1 1 := by
    refine ⟨Instr.jmp (-((B.length : ℤ) + 1)), -((B.length : ℤ) + 1), ?_, by simp [Instr.eff], ?_⟩
    · have := fetch_mid ([c] ++ B) [] (Instr.jmp (-((B.length : ℤ) + 1)))
      have hA : ([c] ++ B).length = 1 + B.length := by simp [Nat.add_comm]
      rw [hA] at this
      simpa [loopWith] using this
    · push_cast; omega
  have := Reach.trans (Reach.trans (Reach.single s1) s2) (Reach.trans (Reach.single s3) hl)
  have e : 1 + w1 + (1 + w2) = 1 + w1 + 1 + w2 := by omega
  rw [e] at this
  exact this

/-- Loop over the spine of a tree: leave at a leaf, run the body at a pair. -/
def loopL (B : List Instr) : List Instr :=
  loopWith (Instr.case ((B.length : ℤ) + 2) ((B.length : ℤ) + 2) ((B.length : ℤ) + 2) 1) B

/-- Counter loop: leave at the leaf `n 0`, run the body otherwise. -/
def loopZ (B : List Instr) : List Instr :=
  loopWith (Instr.case ((B.length : ℤ) + 2) 1 1 1) B

theorem loopL_leaf_eff (B : List Instr) (a : ℕ) (r : List D) :
    (Instr.case ((B.length : ℤ) + 2) ((B.length : ℤ) + 2) ((B.length : ℤ) + 2) 1).eff
      (D.n a :: r) = some (D.n a :: r, 1, (B.length : ℤ) + 2) := by
  simp [Instr.eff]

theorem loopL_pair_eff (B : List Instr) (a b : D) (r : List D) :
    (Instr.case ((B.length : ℤ) + 2) ((B.length : ℤ) + 2) ((B.length : ℤ) + 2) 1).eff
      (D.p a b :: r) = some (D.p a b :: r, 1, 1) := by
  simp [Instr.eff]

theorem loopZ_zero_eff (B : List Instr) (r : List D) :
    (Instr.case ((B.length : ℤ) + 2) 1 1 1).eff (D.n 0 :: r)
      = some (D.n 0 :: r, 1, (B.length : ℤ) + 2) := by
  simp [Instr.eff]

theorem loopZ_ne_eff (B : List Instr) (a : ℕ) (ha : a ≠ 0) (r : List D) :
    (Instr.case ((B.length : ℤ) + 2) 1 1 1).eff (D.n a :: r) = some (D.n a :: r, 1, 1) := by
  simp [Instr.eff, ha]

/-- **Loop over a list spine.**  The state is `t :: G pre`, where `pre` is the reversed list of
processed items and `Inv` is an invariant that survives the step.  One body run takes
`p a b :: G pre` to `b :: G (a :: pre)` with weight at most `M`; the whole loop then costs at most
`length * (M + 2) + 1`. -/
theorem loopL_gen (B : List Instr) (M : ℕ) (G : List D → List D) (Inv : List D → D → Prop)
    (hinv : ∀ pre a b, Inv pre (D.p a b) → Inv (a :: pre) b)
    (hstep : ∀ pre a b, Inv pre (D.p a b) →
      ∃ w ≤ M, Block B (D.p a b :: G pre) (b :: G (a :: pre)) w) :
    ∀ (t : D) (pre : List D), Inv pre t →
      ∃ w ≤ t.toList.length * (M + 2) + 1,
        Block (loopL B) (t :: G pre) (t.term :: G (t.toList.reverse ++ pre)) w := by
  intro t
  induction t with
  | n a =>
    intro pre _
    refine ⟨1, by omega, ?_⟩
    simp only [D.toList, List.reverse_nil, List.nil_append, D.term]
    exact loopWith_exit (loopL_leaf_eff B a _)
  | p a b _ ihb =>
    intro pre hI
    obtain ⟨w1, hw1, b1⟩ := hstep pre a b hI
    obtain ⟨w2, hw2, b2⟩ := ihb (a :: pre) (hinv pre a b hI)
    refine ⟨1 + w1 + 1 + w2, ?_, ?_⟩
    · have e : (b.toList.length + 1) * (M + 2) = b.toList.length * (M + 2) + (M + 2) := by ring
      simp only [D.toList, List.length_cons]
      omega
    · have e : (D.p a b).toList.reverse ++ pre = b.toList.reverse ++ (a :: pre) := by
        simp [D.toList]
      rw [e]
      have ht : (D.p a b).term = b.term := rfl
      rw [ht]
      exact loopWith_step (loopL_pair_eff B a b _) b1 b2

/-- **Counter loop.**  The state at round `i` is `n (k - i) :: G i`; one body run goes from round
`i` to round `i + 1` (for `i < k`) with weight at most `M`. -/
theorem loopZ_gen (B : List Instr) (k M : ℕ) (G : ℕ → List D)
    (hstep : ∀ i, i < k →
      ∃ w ≤ M, Block B (D.n (k - i) :: G i) (D.n (k - (i + 1)) :: G (i + 1)) w) :
    ∀ m i, i + m = k → ∃ w ≤ m * (M + 2) + 1,
      Block (loopZ B) (D.n (k - i) :: G i) (D.n 0 :: G k) w := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have : i = k := by omega
    subst this
    refine ⟨1, by omega, ?_⟩
    simp only [Nat.sub_self]
    exact loopWith_exit (loopZ_zero_eff B _)
  | succ m ih =>
    intro i hi
    have hik : i < k := by omega
    obtain ⟨w1, hw1, b1⟩ := hstep i hik
    obtain ⟨w2, hw2, b2⟩ := ih (i + 1) (by omega)
    refine ⟨1 + w1 + 1 + w2, ?_, ?_⟩
    · have e : (m + 1) * (M + 2) = m * (M + 2) + (M + 2) := by ring
      omega
    · exact loopWith_step (loopZ_ne_eff B (k - i) (by omega) _) b1 b2

/-! ## 3. Specifications of bodies: `BS` and the structural combinators -/

/-- `P` computes `f`: from `x :: r` to `f x :: r`, at a weight bounded by a polynomial in `x.size`. -/
def BS (P : List Instr) (f : D → D) : Prop :=
  ∃ W : D → ℕ, PolyBdd D.size W ∧ ∀ (x : D) (r : List D), BL P (x :: r) (f x :: r) (W x)

theorem BS.of_sp {e : Code} (h : Sp e) : BS (compileBody e) e.eval := h.lift

theorem PolyBdd.pw (c : ℕ) : PolyBdd D.size fun x : D => (x.size + c) ^ c := ⟨c, fun _ => le_rfl⟩

theorem BS.comp {P Q : List Instr} {f g : D → D} (hf : BS P f) (hg : BS Q g)
    (hgs : PolyBdd D.size fun x => (g x).size) : BS (Q ++ P) (fun x => f (g x)) := by
  obtain ⟨Wf, hWf, hf⟩ := hf
  obtain ⟨Wg, hWg, hg⟩ := hg
  refine ⟨fun x => Wg x + Wf (g x), hWg.add (hWf.comp hgs), fun x r => ?_⟩
  exact (hg x r).append (hf (g x) r)

/-- The instruction list for a pair of two bodies. -/
def pairBody (Pf Pg : List Instr) : List Instr :=
  Instr.dup 0 :: (Pg ++ (Instr.roll 1 :: (Pf ++ [Instr.pair])))

/-- The instruction list for a conditional on three bodies. -/
def condBody (Pc Pf Pg : List Instr) : List Instr :=
  Instr.dup 0 :: (Pc ++ caseZ (Instr.drop :: Pg) (Instr.drop :: Pf))

theorem BS.pair {Pf Pg : List Instr} {f g : D → D} (hf : BS Pf f) (hg : BS Pg g)
    (hgs : PolyBdd D.size fun x => (g x).size) :
    BS (pairBody Pf Pg) (fun x => D.p (f x) (g x)) := by
  obtain ⟨Wf, hWf, hf⟩ := hf
  obtain ⟨Wg, hWg, hg⟩ := hg
  refine ⟨fun x => (1 + x.size) + (Wg x + ((1 + ((g x).size + x.size)) + (Wf x + 1))), ?_,
    fun x r => ?_⟩
  · exact ((PolyBdd.const 1).add PolyBdd.self).add
      (hWg.add (((PolyBdd.const 1).add (hgs.add PolyBdd.self)).add (hWf.add (PolyBdd.const 1))))
  · obtain ⟨w1, hw1, b1⟩ := hg x (x :: r)
    obtain ⟨w2, hw2, b2⟩ := hf x (g x :: r)
    have i1 : (Instr.dup 0).eff (x :: r) = some (x :: x :: r, 1 + x.size, 1) := by
      simp [Instr.eff, topw]
    have i2 : (Instr.roll 1).eff (g x :: x :: r) =
        some (x :: g x :: r, 1 + ((g x).size + x.size), 1) := by simp [Instr.eff, topw]
    have i3 : Instr.pair.eff (f x :: g x :: r) = some (D.p (f x) (g x) :: r, 1, 1) := rfl
    have chain := Block.cons i1 (Block.append b1 (Block.cons i2 (Block.append b2 (Block.single i3))))
    refine ⟨_, ?_, chain⟩
    dsimp only
    omega

theorem BS.cond {Pc Pf Pg : List Instr} {c f g : D → D} (hc : BS Pc c) (hf : BS Pf f)
    (hg : BS Pg g) (hcs : PolyBdd D.size fun x => (c x).size) :
    BS (condBody Pc Pf Pg) (fun x => if c x = D.n 0 then g x else f x) := by
  obtain ⟨Wc, hWc, hc⟩ := hc
  obtain ⟨Wf, hWf, hf⟩ := hf
  obtain ⟨Wg, hWg, hg⟩ := hg
  refine ⟨fun x => (1 + x.size) + (Wc x + (((c x).size + 6) + (Wg x + Wf x))), ?_, fun x r => ?_⟩
  · exact ((PolyBdd.const 1).add PolyBdd.self).add
      (hWc.add ((hcs.add (PolyBdd.const 6)).add (hWg.add hWf)))
  · obtain ⟨w0, hw0, b0⟩ := hc x (x :: r)
    have i1 : (Instr.dup 0).eff (x :: r) = some (x :: x :: r, 1 + x.size, 1) := by
      simp [Instr.eff, topw]
    have h0 : (D.n 0).size = 1 := by simp [D.size]
    by_cases hcx : c x = D.n 0
    · obtain ⟨w1, hw1, b1⟩ := hg x r
      have j1 : Instr.drop.eff (D.n 0 :: x :: r) = some (x :: r, 1 + (D.n 0).size, 1) := rfl
      have bz : Block (Instr.drop :: Pg) (D.n 0 :: x :: r) (g x :: r) _ := Block.cons j1 b1
      rw [hcx] at b0
      have chain := Block.cons i1 (Block.append b0
        (caseZ_zero (F := Instr.drop :: Pf) bz))
      have ev : (if c x = D.n 0 then g x else f x) = g x := if_pos hcx
      show BL _ _ ((if c x = D.n 0 then g x else f x) :: r) _
      rw [ev]
      refine ⟨_, ?_, chain⟩
      dsimp only
      rw [hcx]
      omega
    · obtain ⟨w1, hw1, b1⟩ := hf x r
      have j1 : Instr.drop.eff (c x :: x :: r) = some (x :: r, 1 + (c x).size, 1) := rfl
      have bz : Block (Instr.drop :: Pf) (c x :: x :: r) (f x :: r) _ := Block.cons j1 b1
      have chain := Block.cons i1 (Block.append b0
        (caseZ_ne (Z := Instr.drop :: Pg) hcx bz))
      have ev : (if c x = D.n 0 then g x else f x) = f x := if_neg hcx
      show BL _ _ ((if c x = D.n 0 then g x else f x) :: r) _
      rw [ev]
      refine ⟨_, ?_, chain⟩
      dsimp only
      omega

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.loopL_gen
#print axioms LonelyCx.BSM.loopZ_gen
#print axioms LonelyCx.BSM.BS.pair
#print axioms LonelyCx.BSM.BS.cond
