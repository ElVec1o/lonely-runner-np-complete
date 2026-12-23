/-
# BSM bit programs for `sz`, the size of a tree (Stage II-b, block 2, part 3)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM7b` (and so `CxBSM7`, `CxBSM6`, `CxBSM5*`).

What this file does.  `szProg` computes `D.size x` (one for every node, `Nat.size a` for the leaf `a`,
plus one per leaf), using only `zero`, `bit`, `unbit`, `case`, `roll`, `drop`, `pair`, `unpair`,
jumps and the bit program `addProg` (to increment a counter): no weighted arithmetic instruction.

Method.  The work list of trees still to be counted is kept as ONE tree `D.ofList items` on top of
the stack, with the counter `c` below it.  The loop `loopL` runs while that tree is a pair (the list is
non-empty).  One round counts one unit: it pops the head tree `t` and puts back
`[]` if `t = n 0`, `n (a/2)` if `t = n a` with `a != 0`, and `u, v` if `t = p u v`; the counter is
incremented.  Each round lowers the total size of the list by exactly one, so the loop runs
`x.size` rounds and the final counter is `x.size`.

* `loopL_run`: generic run lemma for `loopL` (the analogue of `loopZ_run`).
* `incProg`, `incProg_bl`: increment by `addProg`.
* `szProg_spec`: from `x :: r` reach `n x.size :: r` with weight at most `8000 * (x.size + 1)^3`.
* `sz_replace`: any run of the primitive `sz` of weight `w` is matched by `szProg` with weight at
  most `8000 * w^2`.
* `noArith_szProg`.

What is not done.  Nothing here mentions a Turing machine; weights are those of `Instr.eff`.
-/
import LRSpectrumFull.CxBSM7b

namespace LonelyCx
namespace BSM

/-! ## 1. A generic loop lemma for `loopL` -/

theorem loopL_run {σ : Type} (B : List Instr) (M : ℕ) (emb : σ → List D) (tp : σ → D)
    (nx : σ → σ) (Inv : σ → Prop) (m : σ → ℕ)
    (hemb : ∀ s, ∃ r, emb s = tp s :: r)
    (hinv : ∀ s, Inv s → (∃ a b, tp s = D.p a b) → Inv (nx s))
    (hdec : ∀ s, Inv s → (∃ a b, tp s = D.p a b) → m (nx s) < m s)
    (hstep : ∀ s, Inv s → (∃ a b, tp s = D.p a b) → ∃ w ≤ M, Block B (emb s) (emb (nx s)) w) :
    ∀ (n : ℕ) (s : σ), m s ≤ n → Inv s → ∃ k ≤ n, ∃ w ≤ k * (M + 2) + 1,
      Inv (nx^[k] s) ∧ (∃ a, tp (nx^[k] s) = D.n a) ∧
        Block (loopL B) (emb s) (emb (nx^[k] s)) w := by
  have hexit : ∀ s a, tp s = D.n a → Block (loopL B) (emb s) (emb s) 1 := by
    intro s a h0
    obtain ⟨r, hr⟩ := hemb s
    have : emb s = D.n a :: r := by rw [hr, h0]
    rw [this]
    exact loopWith_exit (loopL_leaf_eff B a r)
  intro n
  induction n with
  | zero =>
    intro s hm hI
    cases htp : tp s with
    | n a => exact ⟨0, le_rfl, 1, by omega, by simpa using hI, ⟨a, by simpa using htp⟩,
        by simpa using hexit s a htp⟩
    | p a b =>
      exfalso
      have := hdec s hI ⟨a, b, htp⟩
      omega
  | succ n ih =>
    intro s hm hI
    cases htp : tp s with
    | n a => exact ⟨0, by omega, 1, by omega, by simpa using hI, ⟨a, by simpa using htp⟩,
        by simpa using hexit s a htp⟩
    | p a b =>
      have hp : ∃ a b, tp s = D.p a b := ⟨a, b, htp⟩
      obtain ⟨w1, hw1, b1⟩ := hstep s hI hp
      have hd := hdec s hI hp
      obtain ⟨k, hk, w2, hw2, hI2, ht2, b2⟩ := ih (nx s) (by omega) (hinv s hI hp)
      refine ⟨k + 1, by omega, 1 + w1 + 1 + w2, ?_, ?_, ?_, ?_⟩
      · have e : (k + 1) * (M + 2) = k * (M + 2) + (M + 2) := by ring
        omega
      · rw [Function.iterate_succ_apply]; exact hI2
      · rw [Function.iterate_succ_apply]; exact ht2
      · rw [Function.iterate_succ_apply]
        obtain ⟨r, hr⟩ := hemb s
        have hc : (Instr.case ((B.length : ℤ) + 2) ((B.length : ℤ) + 2) ((B.length : ℤ) + 2) 1).eff
            (emb s) = some (emb s, 1, 1) := by
          rw [hr, htp]; exact loopL_pair_eff B a b r
        exact loopWith_step hc b1 b2

/-! ## 2. Increment -/

def incProg : List Instr := [Instr.zero, Instr.bit true, Instr.pair] ++ addProg

theorem incProg_bl (c : ℕ) (S : List D) {Q : ℕ} (hc : Nat.size c ≤ Q) :
    BL incProg (D.n c :: S) (D.n (c + 1) :: S) (120 * (Q + 5) ^ 2 + 3) := by
  have s1 : BL [Instr.zero] (D.n c :: S) (D.n 0 :: D.n c :: S) 1 := bl_zero _
  have e1 : Nat.bit true 0 = 1 := rfl
  have s2 : BL [Instr.bit true] (D.n 0 :: D.n c :: S) (D.n 1 :: D.n c :: S) 1 := by
    have := bl_bitB true 0 (D.n c :: S)
    rw [e1] at this
    exact this
  have s3 := bl_pair (D.n 1) (D.n c) S
  obtain ⟨w4, hw4, b4⟩ := addProg_spec (D.p (D.n 1) (D.n c)) S
  have hv : (D.p (D.n 1) (D.n c)).fst.toNat + (D.p (D.n 1) (D.n c)).snd.toNat = c + 1 := by
    show 1 + c = c + 1
    omega
  rw [hv] at b4
  have hs1 : Nat.size 1 = 1 := by simp
  have hsz : (D.p (D.n 1) (D.n c)).size + 1 ≤ Q + 5 := by
    simp only [D.size, hs1]; omega
  have hw4' : w4 ≤ 120 * (Q + 5) ^ 2 := by
    have := Nat.mul_le_mul hsz hsz
    nlinarith
  have s4 : BL addProg (D.p (D.n 1) (D.n c) :: S) (D.n (c + 1) :: S) (120 * (Q + 5) ^ 2) :=
    ⟨w4, hw4', b4⟩
  have := ((s1.append s2).append s3).append s4
  refine this.mono ?_
  omega

/-! ## 3. The round -/

/-- What the head of the work list is replaced by. -/
def stepItems : List D → List D
  | [] => []
  | D.n 0 :: rest => rest
  | D.n (a + 1) :: rest => D.n ((a + 1) / 2) :: rest
  | D.p u v :: rest => u :: v :: rest

abbrev SS := List D × ℕ

def szNx (s : SS) : SS := (stepItems s.1, s.2 + 1)

def szEmb (r : List D) (s : SS) : List D := [D.ofList s.1, D.n s.2] ++ r

def szTp (s : SS) : D := D.ofList s.1

def szMeas (s : SS) : ℕ := (s.1.map D.size).sum

def SzInv (N : ℕ) (s : SS) : Prop := s.2 + (s.1.map D.size).sum = N

theorem stepItems_meas (t : D) (rest : List D) :
    ((stepItems (t :: rest)).map D.size).sum + 1 = ((t :: rest).map D.size).sum := by
  cases t with
  | n a =>
    cases a with
    | zero => simp [stepItems, D.size]; omega
    | succ a =>
      have h := size_half (a + 1) (by omega)
      simp only [stepItems, List.map_cons, List.sum_cons, D.size]
      omega
  | p u v => simp only [stepItems, List.map_cons, List.sum_cons, D.size]; omega

def szPre : List Instr := [Instr.unpair, Instr.roll 2] ++ incProg ++ [Instr.roll 1]

def szLeafZ : List Instr := [Instr.drop, Instr.roll 1]
def szLeafF : List Instr := [Instr.unbit, Instr.roll 2, Instr.roll 1, Instr.pair]
def szLeaf : List Instr := caseZ szLeafZ szLeafF
def szPair : List Instr :=
  [Instr.unpair, Instr.roll 3, Instr.roll 2, Instr.pair, Instr.roll 1, Instr.pair]

def szBody : List Instr := szPre ++ caseLP szLeaf szPair

theorem ofList_size_le (l : List D) : (D.ofList l).size ≤ 2 * (l.map D.size).sum + 1 := by
  rw [D.size_ofList]
  have := len_le_sum_size l
  omega

theorem szPre_bl (t R : D) (c : ℕ) (r : List D) {Q : ℕ} (hts : t.size ≤ Q) (hRs : R.size ≤ Q)
    (hcs : Nat.size c + 1 ≤ Q) (hc1 : Nat.size (c + 1) + 1 ≤ Q) :
    BL szPre (D.p t R :: D.n c :: r) (t :: D.n (c + 1) :: R :: r)
      (120 * (Q + 5) ^ 2 + 5 * Q + 6) := by
  have a1 := bl_unpair t R (D.n c :: r)
  have a2 : BL [Instr.roll 2] (t :: R :: D.n c :: r) (D.n c :: t :: R :: r) (3 * Q + 1) :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n]; omega)
  have a3 := incProg_bl c (t :: R :: r) (Q := Q) (by omega)
  have a4 : BL [Instr.roll 1] (D.n (c + 1) :: t :: R :: r) (t :: D.n (c + 1) :: R :: r)
      (2 * Q + 1) := bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have h1 := (((a1.append a2).append a3).append a4)
  have h2 := h1.mono (W' := 120 * (Q + 5) ^ 2 + 5 * Q + 6) (by omega)
  simpa [szPre, List.append_assoc] using h2

theorem szLeaf0_bl (c' : ℕ) (R : D) (r : List D) {Q : ℕ} (hcs : Nat.size c' + 1 ≤ Q)
    (hRs : R.size ≤ Q) :
    BL (caseLP szLeaf szPair) (D.n 0 :: D.n c' :: R :: r) (R :: D.n c' :: r) (2 * Q + 9) := by
  have d1 := bl_dropn 0 (D.n c' :: R :: r) (W := 2) (by simp)
  have d2 : BL [Instr.roll 1] (D.n c' :: R :: r) (R :: D.n c' :: r) (2 * Q + 1) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have d := d1.append d2
  obtain ⟨w, hw, hb⟩ := d
  have hz : Block szLeaf (D.n 0 :: D.n c' :: R :: r) (R :: D.n c' :: r) (1 + w + 1) :=
    caseZ_zero hb
  exact ⟨1 + (1 + w + 1) + 1, by omega, caseLP_leaf hz⟩

theorem szLeafF_bl (a c' : ℕ) (R : D) (r : List D) {Q : ℕ} (ha : a ≠ 0)
    (has : Nat.size a + 1 ≤ Q) (hcs : Nat.size c' + 1 ≤ Q) (hRs : R.size ≤ Q) :
    BL (caseLP szLeaf szPair) (D.n a :: D.n c' :: R :: r)
      (D.p (D.n (a / 2)) R :: D.n c' :: r) (5 * Q + 10) := by
  have hh := size_half_le a
  have f1 := bl_unbit a (D.n c' :: R :: r)
  have f2 : BL [Instr.roll 2] (D.n (a / 2) :: D.n c' :: R :: r) (R :: D.n (a / 2) :: D.n c' :: r)
      (3 * Q + 1) := bl_roll2 _ _ _ _ (by simp only [dsize_n]; omega)
  have f3 : BL [Instr.roll 1] (R :: D.n (a / 2) :: D.n c' :: r) (D.n (a / 2) :: R :: D.n c' :: r)
      (2 * Q + 1) := bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have f4 := bl_pair (D.n (a / 2)) R (D.n c' :: r)
  have f := (((f1.append f2).append f3).append f4)
  obtain ⟨w, hw, hb⟩ := f
  have hx : D.n a ≠ D.n 0 := fun h => ha (by injection h)
  have hz : Block szLeaf (D.n a :: D.n c' :: R :: r) _ (1 + w) := caseZ_ne hx (by simpa [szLeafF] using hb)
  exact ⟨1 + (1 + w) + 1, by omega, caseLP_leaf hz⟩

theorem szPair_bl (u v R : D) (c' : ℕ) (r : List D) {Q : ℕ} (hu : u.size ≤ Q) (hv : v.size ≤ Q)
    (hcs : Nat.size c' + 1 ≤ Q) (hRs : R.size ≤ Q) (hvR : (D.p v R).size ≤ Q) :
    BL (caseLP szLeaf szPair) (D.p u v :: D.n c' :: R :: r)
      (D.p u (D.p v R) :: D.n c' :: r) (9 * Q + 12) := by
  have p1 := bl_unpair u v (D.n c' :: R :: r)
  have p2 : BL [Instr.roll 3] (u :: v :: D.n c' :: R :: r) (R :: u :: v :: D.n c' :: r)
      (4 * Q + 1) := bl_roll3 _ _ _ _ _ (by simp only [dsize_n]; omega)
  have p3 : BL [Instr.roll 2] (R :: u :: v :: D.n c' :: r) (v :: R :: u :: D.n c' :: r)
      (3 * Q + 1) := bl_roll2 _ _ _ _ (by omega)
  have p4 := bl_pair v R (u :: D.n c' :: r)
  have p5 : BL [Instr.roll 1] (D.p v R :: u :: D.n c' :: r) (u :: D.p v R :: D.n c' :: r)
      (2 * Q + 1) := bl_roll1 _ _ _ (by omega)
  have p6 := bl_pair u (D.p v R) (D.n c' :: r)
  have p := (((((p1.append p2).append p3).append p4).append p5).append p6)
  obtain ⟨w, hw, hb⟩ := p
  exact ⟨1 + w, by omega, caseLP_pair (by simpa [szPair] using hb)⟩

/-- One round of the loop: the head `t` of the list is processed. -/
theorem szRound (N : ℕ) (t : D) (rest : List D) (c : ℕ) (r : List D)
    (hI : c + ((t :: rest).map D.size).sum = N) :
    BL szBody (szEmb r (t :: rest, c)) (szEmb r (szNx (t :: rest, c)))
      (150 * (2 * N + 7) ^ 2) := by
  set Q := 2 * N + 2 with hQ
  have hm := stepItems_meas t rest
  simp only [List.map_cons, List.sum_cons] at hI hm
  have hts : t.size ≤ N := by omega
  have hRl := ofList_size_le rest
  have hRs : (D.ofList rest).size ≤ Q := by omega
  have hcN : c + 1 ≤ N := by
    have := D.size_pos t
    omega
  have hcs : Nat.size c + 1 ≤ Q := by
    have := size_le_self' c; omega
  have hc1 : Nat.size (c + 1) + 1 ≤ Q := by
    have := size_le_self' (c + 1); omega
  have hpre := szPre_bl t (D.ofList rest) c r (Q := Q) (by omega) hRs hcs hc1
  have hB : BL (caseLP szLeaf szPair) (t :: D.n (c + 1) :: D.ofList rest :: r)
      (D.ofList (stepItems (t :: rest)) :: D.n (c + 1) :: r) (9 * Q + 12) := by
    cases t with
    | n a =>
      cases a with
      | zero =>
        have := szLeaf0_bl (c + 1) (D.ofList rest) r (Q := Q) hc1 hRs
        simpa [stepItems, D.ofList] using this.mono (W' := 9 * Q + 12) (by omega)
      | succ a =>
        have hs : Nat.size (a + 1) + 1 ≤ Q := by simp only [D.size] at hts; omega
        have := szLeafF_bl (a + 1) (c + 1) (D.ofList rest) r (Q := Q) (by omega) hs hc1 hRs
        simpa [stepItems, D.ofList] using this.mono (W' := 9 * Q + 12) (by omega)
    | p u v =>
      simp only [D.size] at hts hI
      have hRl2 := ofList_size_le (v :: rest)
      simp only [List.map_cons, List.sum_cons] at hRl2
      have hvR : (D.p v (D.ofList rest)).size ≤ Q := by
        have : (D.p v (D.ofList rest)) = D.ofList (v :: rest) := rfl
        rw [this]; omega
      have := szPair_bl u v (D.ofList rest) (c + 1) r (Q := Q) (by omega) (by omega) hc1 hRs hvR
      simpa [stepItems, D.ofList] using this.mono (W' := 9 * Q + 12) (by omega)
  have e : 2 * N + 7 = Q + 5 := by omega
  have h3 := (hpre.append hB).mono (W' := 150 * (2 * N + 7) ^ 2) (by rw [e]; nlinarith)
  simpa [szBody, szEmb, szNx, D.ofList, List.append_assoc] using h3

/-! ## 4. The program and its specification -/

def szSetup : List Instr := [Instr.zero, Instr.zero, Instr.roll 2, Instr.pair]

def szProg : List Instr := szSetup ++ loopL szBody ++ [Instr.drop]

theorem noArith_szProg : noArith szProg = true := by decide +kernel

theorem szProg_spec (x : D) (r : List D) :
    ∃ w ≤ 8000 * (x.size + 1) ^ 3, Block szProg (x :: r) (D.n x.size :: r) w := by
  set N := x.size with hN
  have u1 : BL [Instr.zero] (x :: r) (D.n 0 :: x :: r) 1 := bl_zero _
  have u2 : BL [Instr.zero] (D.n 0 :: x :: r) (D.n 0 :: D.n 0 :: x :: r) 1 := bl_zero _
  have u3 : BL [Instr.roll 2] (D.n 0 :: D.n 0 :: x :: r) (x :: D.n 0 :: D.n 0 :: r) (N + 4) :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n, Nat.size_zero]; omega)
  have u4 := bl_pair x (D.n 0) (D.n 0 :: r)
  have setup : BL szSetup (x :: r) (szEmb r ([x], 0)) (N + 8) := by
    have := ((u1.append u2).append u3).append u4
    refine (by simpa [szSetup, szEmb, D.ofList] using this.mono (W' := N + 8) (by omega))
  have run := loopL_run (σ := SS) szBody (150 * (2 * N + 7) ^ 2) (szEmb r) szTp szNx (SzInv N)
    szMeas (fun s => ⟨[D.n s.2] ++ r, rfl⟩)
    (fun s h hp => by
      obtain ⟨items, c⟩ := s
      cases items with
      | nil => obtain ⟨a, b, hh⟩ := hp; simp [szTp, D.ofList] at hh
      | cons t rest =>
        have := stepItems_meas t rest
        simp only [SzInv, szNx, List.map_cons, List.sum_cons] at h this ⊢
        omega)
    (fun s h hp => by
      obtain ⟨items, c⟩ := s
      cases items with
      | nil => obtain ⟨a, b, hh⟩ := hp; simp [szTp, D.ofList] at hh
      | cons t rest =>
        have := stepItems_meas t rest
        simp only [szMeas, szNx]
        omega)
    (fun s h hp => by
      obtain ⟨items, c⟩ := s
      cases items with
      | nil => obtain ⟨a, b, hh⟩ := hp; simp [szTp, D.ofList] at hh
      | cons t rest =>
        obtain ⟨w, hw, hb⟩ := szRound N t rest c r h
        exact ⟨w, hw, hb⟩)
    N ([x], 0) (by simp [szMeas, hN]) (by simp [SzInv, hN])
  obtain ⟨k, hk, w, hw, hI, ⟨a, ht⟩, hb⟩ := run
  generalize hq : szNx^[k] ([x], 0) = q at hI ht hb
  obtain ⟨items, c⟩ := q
  have hitems : items = [] := by
    cases items with
    | nil => rfl
    | cons t rest => simp [szTp, D.ofList] at ht
  subst hitems
  have hc : c = N := by simpa [SzInv] using hI
  subst hc
  have cl : BL [Instr.drop] (D.n 0 :: D.n N :: r) (D.n N :: r) 2 := bl_dropn 0 _ (by simp)
  have L : BL (loopL szBody) (szEmb r ([x], 0)) (D.n 0 :: D.n N :: r)
      (N * (150 * (2 * N + 7) ^ 2 + 2) + 1) := by
    refine ⟨w, hw.trans ?_, by simpa [szEmb, D.ofList] using hb⟩
    have := Nat.mul_le_mul_right (150 * (2 * N + 7) ^ 2 + 2) hk
    omega
  have chain := (setup.append L).append cl
  obtain ⟨w0, hw0, hb0⟩ := chain
  refine ⟨w0, hw0.trans ?_, by simpa [szProg, List.append_assoc] using hb0⟩
  nlinarith [Nat.zero_le N]

theorem eff_sz_off (S : List D) (T : List D) (w : ℕ) (o : ℤ)
    (h : Instr.sz.eff S = some (T, w, o)) : o = 1 := eff_prim_off Instr.sz rfl S T w o h

/-- Replacing the primitive: any run of the primitive `sz` is matched by `szProg`. -/
theorem sz_replace {S T : List D} {w : ℕ} (h : Block [Instr.sz] S T w) :
    ∃ w' ≤ 8000 * w ^ 2, Block szProg S T w' := by
  have he := block_single_inv (fun S T w o h => eff_sz_off S T w o h) h
  rcases S with _ | ⟨x, S⟩
  · simp [Instr.eff] at he
  · simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    obtain ⟨w', hw', hb⟩ := szProg_spec x S
    refine ⟨w', ?_, hb⟩
    have : (x.size + 1) ^ 3 ≤ ((x.size + 1) * (x.size + 1)) ^ 2 := by
      have h1 : 1 ≤ x.size + 1 := by omega
      calc (x.size + 1) ^ 3 ≤ (x.size + 1) ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
        _ = _ := by ring
    omega

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.szProg_spec
#print axioms LonelyCx.BSM.sz_replace
#print axioms LonelyCx.BSM.noArith_szProg
