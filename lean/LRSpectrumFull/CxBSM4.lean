/-
# BSM: the clocked iteration `iter` (Stage II-a, block 2, part 4)

STATUS: stack machine over binary trees; not Turing machines; Turing-machine soundness not formalised.

Imports `CxBSM3c` (so, transitively, `CxBSM3`, `CxBSM2`, `CxCost`).

What this file does.  `iterC c g h cnt x` runs `min (cnt x).toNat B` rounds, `B = (|x|+c)^c`, each
round replacing the state `s` by `clip B (h (x, s))`, starting from `clip B (g x)`.  The compiled
program `iterProg` keeps the stack `[k, s, n B, x]` with `k` the number of rounds still to do:

* setup: compute `B` with the compiled term `clockCode c` (a `Code.Simple` term, so it is covered by
  `compile_blocks`), compute `cnt x`, turn it into a leaf, take `k = a - (a - B)` (that is `min a B`
  with the machine's truncated subtraction), compute `clip B (g x)` with the compiled term `clipCode`;
* a counter loop (`loopZ`): decrement `k` with `sub`, run the compiled `h` on `(x, s)`, clip the result;
* clean up.

* `clockCode`, `clipCode`, `clockCode_eval`, `clipCode_eval`: the two helper terms.
* `iter_round`, `iter_loop`, `iter_setup`: one round, the whole loop, the setup.
* `bs_iter`: `BS (iterProg c Pg Ph Pc) (iterC c g h cnt)` from `BS` specifications of `g`, `h`, `cnt`
  and the size bounds of `PT`.

What is not done.  Nothing here mentions a Turing machine; weights are a definition.
-/
import LRSpectrumFull.CxBSM3c

set_option linter.unusedSimpArgs false

namespace LonelyCx
namespace BSM

/-! ## 1. Two helper terms: the clock and the clip -/

/-- `s ↦ s^k` on leaves, by `k` multiplications. -/
def powCode : ℕ → Code
  | 0 => Code.const (D.n 1)
  | k + 1 => Code.comp Code.mul (Code.pair (powCode k) Code.id)

/-- `x ↦ n ((|x| + c)^c)`. -/
def clockCode (c : ℕ) : Code :=
  Code.comp (powCode c) (Code.comp Code.add (Code.pair Code.sz (Code.const (D.n c))))

/-- `p v (n B) ↦ clip B v`. -/
def clipCode : Code :=
  Code.cond (Code.comp Code.sub (Code.pair (Code.comp Code.sz Code.fst) Code.snd))
    (Code.const (D.n 0)) Code.fst

theorem powCode_simple (k : ℕ) : (powCode k).Simple := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨trivial, ih, trivial⟩

theorem clockCode_simple (c : ℕ) : (clockCode c).Simple :=
  ⟨powCode_simple c, trivial, trivial, trivial⟩

theorem clipCode_simple : clipCode.Simple := ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩, trivial, trivial⟩

theorem powCode_eval (k s : ℕ) : (powCode k).eval (D.n s) = D.n (s ^ k) := by
  induction k with
  | zero => simp [powCode, Code.eval]
  | succ k ih => simp [powCode, Code.eval, ih, D.fst, D.snd, D.toNat, pow_succ]

theorem clockCode_eval (c : ℕ) (x : D) : (clockCode c).eval x = D.n ((x.size + c) ^ c) := by
  simp [clockCode, Code.eval, powCode_eval, D.fst, D.snd, D.toNat]

theorem clipCode_eval (v : D) (Bn : ℕ) : clipCode.eval (D.p v (D.n Bn)) = D.clip Bn v := by
  by_cases h : v.size ≤ Bn
  · have h1 : v.size - Bn = 0 := by omega
    simp [clipCode, Code.eval, D.fst, D.snd, D.toNat, D.clip, h, h1]
  · have h1 : ¬ (v.size - Bn = 0) := by omega
    simp [clipCode, Code.eval, D.fst, D.snd, D.toNat, D.clip, h, h1]

theorem bs_clock (c : ℕ) : BS (compileBody (clockCode c)) (fun x => D.n ((x.size + c) ^ c)) := by
  have h := BS.of_sp (compile_blocks _ (clockCode_simple c))
  have e : (clockCode c).eval = fun x => D.n ((x.size + c) ^ c) := funext (clockCode_eval c)
  rw [e] at h
  exact h

theorem bs_clip : BS (compileBody clipCode) clipCode.eval :=
  BS.of_sp (compile_blocks _ clipCode_simple)

/-! ## 2. The leaf conversion -/

def toLeaf : List Instr := caseLP [] [Instr.drop, Instr.zero]

theorem bl_toLeaf (y : D) (r : List D) : BL toLeaf (y :: r) (D.n y.toNat :: r) (y.size + 4) := by
  unfold toLeaf
  cases y with
  | n a =>
    refine ⟨1 + 0 + 1, by simp [D.size], caseLP_leaf (Block.nil _)⟩
  | p a b =>
    have h : Block [Instr.drop, Instr.zero] (D.p a b :: r) (D.n 0 :: r)
        (1 + (D.p a b).size + 1) := Block.cons (S1 := r) rfl (Block.single rfl)
    exact ⟨1 + (1 + (D.p a b).size + 1), by simp [D.size]; omega, caseLP_pair h⟩

/-! ## 3. One round -/

def roundBody (Ph clipB : List Instr) : List Instr :=
  [Instr.zero, Instr.bit true, Instr.roll 1, Instr.pair, Instr.sub, Instr.roll 1] ++
    [Instr.dup 3, Instr.pair] ++ Ph ++ [Instr.dup 2, Instr.roll 1, Instr.pair] ++ clipB ++
    [Instr.roll 1]

theorem iter_round {Ph clipB : List Instr} {h : D → D} {Wh Wp : D → ℕ}
    (hh : ∀ (y : D) (r : List D), BL Ph (y :: r) (h y :: r) (Wh y))
    (clp : ∀ (v : D) (Bn : ℕ) (r : List D),
      BL clipB (D.p v (D.n Bn) :: r) (D.clip Bn v :: r) (Wp (D.p v (D.n Bn))))
    (x s : D) (Bv m : ℕ) (r : List D) :
    BL (roundBody Ph clipB) (D.n m :: s :: D.n Bv :: x :: r)
      (D.n (m - 1) :: D.clip Bv (h (D.p x s)) :: D.n Bv :: x :: r)
      (40 + 2 * (D.n m).size + 4 * (D.n (m - 1)).size + 2 * s.size + 3 * (D.n Bv).size + x.size
        + 2 * (h (D.p x s)).size + (D.clip Bv (h (D.p x s))).size + Wh (D.p x s)
        + Wp (D.p (h (D.p x s)) (D.n Bv))) := by
  have e1 : Nat.bit true 0 = 1 := by decide
  have s1 := bl_zero (D.n m :: s :: D.n Bv :: x :: r)
  have s2 := bl_bit true 0 (D.n m :: s :: D.n Bv :: x :: r)
  have s3 := bl_roll 1 (S := D.n (Nat.bit true 0) :: D.n m :: s :: D.n Bv :: x :: r) (v := D.n m)
    (rest := s :: D.n Bv :: x :: r) rfl
  have s4 := bl_pair (D.n m) (D.n (Nat.bit true 0)) (s :: D.n Bv :: x :: r)
  have s5 := (bl_sub (D.p (D.n m) (D.n (Nat.bit true 0))) (s :: D.n Bv :: x :: r)).cast
    (T' := D.n (m - 1) :: s :: D.n Bv :: x :: r) (by simp [D.fst, D.snd, D.toNat, e1])
  have s6 := bl_roll 1 (S := D.n (m - 1) :: s :: D.n Bv :: x :: r) (v := s)
    (rest := D.n Bv :: x :: r) rfl
  have s7 := bl_dup 3 (S := s :: D.n (m - 1) :: D.n Bv :: x :: r) (v := x) (rest := r) rfl
  have s8 := bl_pair x s (D.n (m - 1) :: D.n Bv :: x :: r)
  have s9 := hh (D.p x s) (D.n (m - 1) :: D.n Bv :: x :: r)
  have s10 := bl_dup 2 (S := h (D.p x s) :: D.n (m - 1) :: D.n Bv :: x :: r) (v := D.n Bv)
    (rest := x :: r) rfl
  have s11 := bl_roll 1 (S := D.n Bv :: h (D.p x s) :: D.n (m - 1) :: D.n Bv :: x :: r)
    (v := h (D.p x s)) (rest := D.n (m - 1) :: D.n Bv :: x :: r) rfl
  have s12 := bl_pair (h (D.p x s)) (D.n Bv) (D.n (m - 1) :: D.n Bv :: x :: r)
  have s13 := clp (h (D.p x s)) Bv (D.n (m - 1) :: D.n Bv :: x :: r)
  have s14 := bl_roll 1 (S := D.clip Bv (h (D.p x s)) :: D.n (m - 1) :: D.n Bv :: x :: r)
    (v := D.n (m - 1)) (rest := D.n Bv :: x :: r) rfl
  have hA := s1.append (s2.append (s3.append (s4.append (s5.append s6))))
  have hB := s7.append s8
  have hC := s10.append (s11.append s12)
  have h1 := (((hA.append hB).append s9).append hC).append s13
  have h2 := h1.append s14
  refine h2.mono ?_
  simp [topw, D.size, Nat.bit]
  omega

theorem iterSt_succ (c : ℕ) (g h : D → D) (x : D) (i : ℕ) :
    iterSt c g h x (i + 1) = D.clip ((x.size + c) ^ c) (h (D.p x (iterSt c g h x i))) := by
  unfold iterSt
  rw [Function.iterate_succ_apply']

theorem iterSt_zero (c : ℕ) (g h : D → D) (x : D) :
    iterSt c g h x 0 = D.clip ((x.size + c) ^ c) (g x) := rfl

/-- The loop: `kk` rounds, each of weight at most `52 + 12 Bv + |x| + 2 Q + P + Rc`. -/
theorem iter_loop {Ph clipB : List Instr} {g h : D → D} {Wh Wp : D → ℕ}
    (hh : ∀ (y : D) (r : List D), BL Ph (y :: r) (h y :: r) (Wh y))
    (clp : ∀ (v : D) (Bn : ℕ) (r : List D),
      BL clipB (D.p v (D.n Bn) :: r) (D.clip Bn v :: r) (Wp (D.p v (D.n Bn))))
    (c : ℕ) (x : D) (r : List D) (kk P Q Rc : ℕ)
    (hkk : kk ≤ (x.size + c) ^ c)
    (hP : ∀ s : D, s.size ≤ (x.size + c) ^ c + 1 → Wh (D.p x s) ≤ P)
    (hQ : ∀ s : D, s.size ≤ (x.size + c) ^ c + 1 → (h (D.p x s)).size ≤ Q)
    (hR : ∀ v : D, v.size ≤ Q → Wp (D.p v (D.n ((x.size + c) ^ c))) ≤ Rc) :
    ∃ w ≤ (x.size + c) ^ c * (52 + 12 * (x.size + c) ^ c + x.size + 2 * Q + P + Rc + 2) + 1,
      Block (loopZ (roundBody Ph clipB))
        (D.n kk :: iterSt c g h x 0 :: D.n ((x.size + c) ^ c) :: x :: r)
        (D.n 0 :: iterSt c g h x kk :: D.n ((x.size + c) ^ c) :: x :: r) w := by
  have key := loopZ_gen (roundBody Ph clipB) kk (52 + 12 * (x.size + c) ^ c + x.size + 2 * Q + P + Rc)
    (fun i => iterSt c g h x i :: D.n ((x.size + c) ^ c) :: x :: r)
    (by
      intro i hi
      obtain ⟨w, hw, hb⟩ := iter_round hh clp x (iterSt c g h x i) ((x.size + c) ^ c) (kk - i) r
      refine ⟨w, ?_, ?_⟩
      · have hs := iterSt_size_le c g h x i
        have hQ' := hQ (iterSt c g h x i) hs
        have hP' := hP (iterSt c g h x i) hs
        have hR' := hR (h (D.p x (iterSt c g h x i))) hQ'
        have hcl := D.size_clip_le ((x.size + c) ^ c) (h (D.p x (iterSt c g h x i)))
        have h1 := size_le_self' (kk - i)
        have h2 := size_le_self' (kk - i - 1)
        have h3 := size_le_self' ((x.size + c) ^ c)
        simp only [D.size] at hw hs hcl ⊢
        omega
      · have e1 : kk - i - 1 = kk - (i + 1) := by omega
        have e2 := iterSt_succ c g h x i
        show Block _ _ (D.n (kk - (i + 1)) :: iterSt c g h x (i + 1) :: D.n ((x.size + c) ^ c) :: x :: r) w
        rw [e2, ← e1]
        exact hb)
    kk 0 (by omega)
  obtain ⟨w, hw, hb⟩ := key
  have hm := Nat.mul_le_mul_right (52 + 12 * (x.size + c) ^ c + x.size + 2 * Q + P + Rc + 2) hkk
  exact ⟨w, by omega, by simpa using hb⟩

/-! ## 4. The program and its specification -/

def minSeq : List Instr :=
  [Instr.dup 1, Instr.dup 1, Instr.pair, Instr.sub, Instr.roll 1, Instr.pair, Instr.sub]

def iterProg (c : ℕ) (Pg Ph Pc : List Instr) : List Instr :=
  [Instr.dup 0] ++ compileBody (clockCode c) ++ [Instr.dup 1] ++ Pc ++ toLeaf ++ minSeq ++
    [Instr.dup 2] ++ Pg ++ [Instr.dup 2, Instr.roll 1, Instr.pair] ++ compileBody clipCode ++
    [Instr.roll 1] ++ loopZ (roundBody Ph (compileBody clipCode)) ++
    [Instr.drop, Instr.roll 1, Instr.drop, Instr.roll 1, Instr.drop]

def iterW (s0 Bv Qc Qg Q P Wk Wc Wg Rc : ℕ) : ℕ :=
  100 + 60 * (s0 + Bv + Qc + Qg + Q + 2) + Wk + Wc + Wg + 2 * Rc + P
    + Bv * (52 + 12 * Bv + s0 + 2 * Q + P + Rc + 2)

theorem bs_iter {c : ℕ} {g h cnt : D → D} {Pg Ph Pc : List Instr}
    (hg : BS Pg g) (hh : BS Ph h) (hc : BS Pc cnt) (hgp : PT g) (hhp : PT h) (hcp : PT cnt) :
    BS (iterProg c Pg Ph Pc) (iterC c g h cnt) := by
  obtain ⟨Wg, ⟨cg, hcg⟩, hg⟩ := hg
  obtain ⟨Wh, ⟨ch, hch⟩, hh⟩ := hh
  obtain ⟨Wc, ⟨cc, hcc⟩, hc⟩ := hc
  obtain ⟨zg, hzg⟩ := hgp.size_le
  obtain ⟨zh, hzh⟩ := hhp.size_le
  obtain ⟨zc, hzc⟩ := hcp.size_le
  obtain ⟨Wk, ⟨ck, hck⟩, hk⟩ := bs_clock c
  obtain ⟨Wp, ⟨cp, hcp'⟩, hp⟩ := bs_clip
  have hBv : PolyBdd D.size fun x : D => (x.size + c) ^ c := PolyBdd.pw c
  have hW2 : PolyBdd D.size fun x : D => x.size + (x.size + c) ^ c + 2 :=
    (PolyBdd.self.add hBv).add (PolyBdd.const 2)
  have hP : PolyBdd D.size fun x : D => (x.size + (x.size + c) ^ c + 2 + ch) ^ ch :=
    polyBdd_pow hW2 ch
  have hQ : PolyBdd D.size fun x : D => (x.size + (x.size + c) ^ c + 2 + zh) ^ zh :=
    polyBdd_pow hW2 zh
  have hQc : PolyBdd D.size fun x : D => (x.size + zc) ^ zc := PolyBdd.pw zc
  have hQg : PolyBdd D.size fun x : D => (x.size + zg) ^ zg := PolyBdd.pw zg
  have hWk : PolyBdd D.size fun x : D => (x.size + ck) ^ ck := PolyBdd.pw ck
  have hWc : PolyBdd D.size fun x : D => (x.size + cc) ^ cc := PolyBdd.pw cc
  have hWg : PolyBdd D.size fun x : D => (x.size + cg) ^ cg := PolyBdd.pw cg
  have hW3 : PolyBdd D.size fun x : D =>
      (x.size + (x.size + c) ^ c + 2 + zh) ^ zh + (x.size + zg) ^ zg + (x.size + c) ^ c + 2 :=
    ((hQ.add hQg).add hBv).add (PolyBdd.const 2)
  have hRc : PolyBdd D.size fun x : D =>
      ((x.size + (x.size + c) ^ c + 2 + zh) ^ zh + (x.size + zg) ^ zg + (x.size + c) ^ c + 2
        + cp) ^ cp := polyBdd_pow hW3 cp
  refine ⟨fun x => iterW x.size ((x.size + c) ^ c) ((x.size + zc) ^ zc) ((x.size + zg) ^ zg)
      ((x.size + (x.size + c) ^ c + 2 + zh) ^ zh) ((x.size + (x.size + c) ^ c + 2 + ch) ^ ch)
      ((x.size + ck) ^ ck) ((x.size + cc) ^ cc) ((x.size + cg) ^ cg)
      (((x.size + (x.size + c) ^ c + 2 + zh) ^ zh + (x.size + zg) ^ zg + (x.size + c) ^ c + 2
        + cp) ^ cp), ?_, fun x r => ?_⟩
  · have hM : PolyBdd D.size fun x : D =>
        52 + 12 * (x.size + c) ^ c + x.size + 2 * (x.size + (x.size + c) ^ c + 2 + zh) ^ zh
          + (x.size + (x.size + c) ^ c + 2 + ch) ^ ch
          + ((x.size + (x.size + c) ^ c + 2 + zh) ^ zh + (x.size + zg) ^ zg + (x.size + c) ^ c + 2
            + cp) ^ cp + 2 :=
      ((((((PolyBdd.const 52).add ((PolyBdd.const 12).mul hBv)).add PolyBdd.self).add
        ((PolyBdd.const 2).mul hQ)).add hP).add hRc).add (PolyBdd.const 2)
    exact (((((((PolyBdd.const 100).add ((PolyBdd.const 60).mul
      (((((PolyBdd.self.add hBv).add hQc).add hQg).add hQ).add (PolyBdd.const 2)))).add hWk).add
      hWc).add hWg).add ((PolyBdd.const 2).mul hRc)).add hP).add (hBv.mul hM)
  · dsimp only
    -- abbreviations of the numeric bounds
    have hBv2 : Nat.size ((x.size + c) ^ c) ≤ (x.size + c) ^ c := size_le_self' _
    have hQcx := hzc x
    have hQgx := hzg x
    simp only at hQcx hQgx
    -- the setup
    have d0 := bl_dup 0 (S := x :: r) (v := x) (rest := r) rfl
    have ck' : BL (compileBody (clockCode c)) (x :: x :: r) (D.n ((x.size + c) ^ c) :: x :: r) (Wk x) :=
      hk x (x :: r)
    have d1 := bl_dup 1 (S := D.n ((x.size + c) ^ c) :: x :: r) (v := x) (rest := r) rfl
    have cn := hc x (D.n ((x.size + c) ^ c) :: x :: r)
    have tl := bl_toLeaf (cnt x) (D.n ((x.size + c) ^ c) :: x :: r)
    obtain ⟨a, ha⟩ : ∃ a, a = (cnt x).toNat := ⟨_, rfl⟩
    rw [← ha] at tl
    have m1 := bl_dup 1 (S := D.n a :: D.n ((x.size + c) ^ c) :: x :: r)
      (v := D.n ((x.size + c) ^ c)) (rest := x :: r) rfl
    have m2 := bl_dup 1 (S := D.n ((x.size + c) ^ c) :: D.n a :: D.n ((x.size + c) ^ c) :: x :: r)
      (v := D.n a) (rest := D.n ((x.size + c) ^ c) :: x :: r) rfl
    have m3 := bl_pair (D.n a) (D.n ((x.size + c) ^ c)) (D.n a :: D.n ((x.size + c) ^ c) :: x :: r)
    have m4 := (bl_sub (D.p (D.n a) (D.n ((x.size + c) ^ c)))
      (D.n a :: D.n ((x.size + c) ^ c) :: x :: r)).cast
      (T' := D.n (a - (x.size + c) ^ c) :: D.n a :: D.n ((x.size + c) ^ c) :: x :: r)
      (by simp [D.fst, D.snd, D.toNat])
    have m5 := bl_roll 1 (S := D.n (a - (x.size + c) ^ c) :: D.n a :: D.n ((x.size + c) ^ c) :: x :: r)
      (v := D.n a) (rest := D.n ((x.size + c) ^ c) :: x :: r) rfl
    have m6 := bl_pair (D.n a) (D.n (a - (x.size + c) ^ c)) (D.n ((x.size + c) ^ c) :: x :: r)
    have m7 := (bl_sub (D.p (D.n a) (D.n (a - (x.size + c) ^ c)))
      (D.n ((x.size + c) ^ c) :: x :: r)).cast
      (T' := D.n (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
      (by simp [D.fst, D.snd, D.toNat]; omega)
    have d2 := bl_dup 2 (S := D.n (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
      (v := x) (rest := r) rfl
    have gg := hg x (D.n (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
    have d3 := bl_dup 2 (S := g x :: D.n (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
      (v := D.n ((x.size + c) ^ c)) (rest := x :: r) rfl
    have ro := bl_roll 1 (S := D.n ((x.size + c) ^ c) :: g x :: D.n (min a ((x.size + c) ^ c)) ::
      D.n ((x.size + c) ^ c) :: x :: r) (v := g x)
      (rest := D.n (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r) rfl
    have pr := bl_pair (g x) (D.n ((x.size + c) ^ c))
      (D.n (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
    have clp : ∀ (v : D) (Bn : ℕ) (r : List D),
        BL (compileBody clipCode) (D.p v (D.n Bn) :: r) (D.clip Bn v :: r) (Wp (D.p v (D.n Bn))) := by
      intro v Bn r
      exact (hp (D.p v (D.n Bn)) r).cast (by rw [clipCode_eval])
    have cl1 := clp (g x) ((x.size + c) ^ c)
      (D.n (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
    have ro2 := bl_roll 1 (S := D.clip ((x.size + c) ^ c) (g x) ::
      D.n (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
      (v := D.n (min a ((x.size + c) ^ c))) (rest := D.n ((x.size + c) ^ c) :: x :: r) rfl
    -- the loop
    have hkk : min a ((x.size + c) ^ c) ≤ (x.size + c) ^ c := min_le_right _ _
    have hP : ∀ s : D, s.size ≤ (x.size + c) ^ c + 1 →
        Wh (D.p x s) ≤ (x.size + (x.size + c) ^ c + 2 + ch) ^ ch := by
      intro s hs
      refine (hch _).trans (Nat.pow_le_pow_left ?_ ch)
      simp only [D.size]; omega
    have hQ : ∀ s : D, s.size ≤ (x.size + c) ^ c + 1 →
        (h (D.p x s)).size ≤ (x.size + (x.size + c) ^ c + 2 + zh) ^ zh := by
      intro s hs
      refine (hzh _).trans (Nat.pow_le_pow_left ?_ zh)
      simp only [D.size]; omega
    have hR : ∀ v : D, v.size ≤ (x.size + (x.size + c) ^ c + 2 + zh) ^ zh + (x.size + zg) ^ zg →
        Wp (D.p v (D.n ((x.size + c) ^ c))) ≤
          ((x.size + (x.size + c) ^ c + 2 + zh) ^ zh + (x.size + zg) ^ zg + (x.size + c) ^ c + 2
            + cp) ^ cp := by
      intro v hv
      refine (hcp' _).trans (Nat.pow_le_pow_left ?_ cp)
      simp only [D.size]; omega
    obtain ⟨wl, hwl, hbl⟩ := iter_loop (g := g) (Ph := Ph) (clipB := compileBody clipCode) hh clp c x r
      (min a ((x.size + c) ^ c)) _ _ _ hkk hP hQ (fun v hv => hR v (by omega))
    have lp : BL (loopZ (roundBody Ph (compileBody clipCode)))
        (D.n (min a ((x.size + c) ^ c)) :: iterSt c g h x 0 :: D.n ((x.size + c) ^ c) :: x :: r)
        (D.n 0 :: iterSt c g h x (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r) wl :=
      ⟨wl, le_rfl, hbl⟩
    -- the clean-up
    have f1 := bl_drop (D.n 0) (iterSt c g h x (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
    have f2 := bl_roll 1 (S := iterSt c g h x (min a ((x.size + c) ^ c)) :: D.n ((x.size + c) ^ c) :: x :: r)
      (v := D.n ((x.size + c) ^ c)) (rest := x :: r) rfl
    have f3 := bl_drop (D.n ((x.size + c) ^ c)) (iterSt c g h x (min a ((x.size + c) ^ c)) :: x :: r)
    have f4 := bl_roll 1 (S := iterSt c g h x (min a ((x.size + c) ^ c)) :: x :: r) (v := x) (rest := r) rfl
    have f5 := bl_drop x (iterSt c g h x (min a ((x.size + c) ^ c)) :: r)
    have cl1 := cl1
    have hna := D.size_toNat_le (cnt x)
    rw [← ha] at hna
    have hsub : Nat.size (a - (x.size + c) ^ c) ≤ Nat.size a := Nat.size_le_size (Nat.sub_le _ _)
    have hkkS : Nat.size (min a ((x.size + c) ^ c)) ≤ (x.size + c) ^ c :=
      (size_le_self' _).trans (min_le_right _ _)
    have hcl0 := D.size_clip_le ((x.size + c) ^ c) (g x)
    have hWpg := hR (g x) (by omega)
    have hfin := iterSt_size_le c g h x (min a ((x.size + c) ^ c))
    have hWk' := hck x
    have hWc' := hcc x
    have hWg' := hcg x
    have full := (((((((((((d0.append ck').append d1).append cn).append tl).append
      (m1.append (m2.append (m3.append (m4.append (m5.append (m6.append m7))))))).append d2).append
      gg).append (d3.append (ro.append pr))).append cl1).append ro2).append lp).append
      (f1.append (f2.append (f3.append (f4.append f5))))
    subst ha
    refine full.mono ?_
    unfold iterW
    simp [topw, D.size] at hna hsub hkkS hcl0 hQcx hQgx ⊢
    omega

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.bs_iter
