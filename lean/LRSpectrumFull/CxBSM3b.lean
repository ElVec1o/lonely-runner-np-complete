/-
# BSM list loops (Stage II-a, block 2, part 2): reversal, `sumL`, `prodL`, `mapP`

STATUS: stack machine over binary trees; not Turing machines; Turing-machine soundness not formalised.

Imports `CxBSM3` (loop combinators, `BL`, `BS`).

What this file does.  Each list primitive is compiled to a loop over the spine of its argument,
built with `loopL`; the loop invariant records how much of the list is processed and bounds the size
of every value on the stack, so that the weight of a round is bounded uniformly and the whole loop
costs at most `length * (round bound + 2) + 1`.

* `revLoop`, `rev_spec`: move the items of a list spine onto an accumulator list (reversal).
* `sumProg`, `bs_sumL`; `prodProg`, `bs_prodL`: accumulator loops with `add` and `mul`.
* `mapProg`, `bs_mapP`: for `mapP f` given a compiled body of `f`: loop with the body of `f`, then
  reverse the accumulator.

What is not done.  Nothing here mentions a Turing machine; weights are a definition.
-/
import LRSpectrumFull.CxBSM3

set_option linter.unusedSimpArgs false

namespace LonelyCx
namespace BSM

/-! ## 1. Small facts on trees and lists -/

theorem term_size_le (t : D) : t.term.size ≤ t.size := by
  induction t with
  | n a => simp [D.term]
  | p a b _ ihb =>
    have := D.size_pos a
    simp only [D.term, D.size]
    omega

theorem term_ofList (l : List D) : (D.ofList l).term = D.n 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [D.ofList, D.term] using ih

/-! ## 2. Reversal -/

def revBody : List Instr := [Instr.unpair, Instr.roll 2, Instr.roll 1, Instr.pair, Instr.roll 1]

def revLoop : List Instr := loopL revBody

theorem rev_step (a b A : D) (S0 : List D) :
    BL revBody (D.p a b :: A :: S0) (b :: D.p a A :: S0)
      (7 + 3 * a.size + 2 * b.size + 3 * A.size) := by
  have s1 := bl_unpair a b (A :: S0)
  have s2 := bl_roll 2 (S := a :: b :: A :: S0) (v := A) (rest := S0) rfl
  have s3 := bl_roll 1 (S := A :: a :: b :: S0) (v := a) (rest := b :: S0) rfl
  have s4 := bl_pair a A (b :: S0)
  have s5 := bl_roll 1 (S := D.p a A :: b :: S0) (v := b) (rest := S0) rfl
  have h := s1.append (s2.append (s3.append (s4.append s5)))
  refine h.mono ?_
  simp [topw, D.size]
  omega

theorem rev_spec (t : D) (rl : List D) (S0 : List D) :
    ∃ w ≤ t.size * (9 + 3 * (t.size + (D.ofList rl).size)) + 1,
      Block revLoop (t :: D.ofList rl :: S0)
        (t.term :: D.ofList (t.toList.reverse ++ rl) :: S0) w := by
  have key := loopL_gen revBody (7 + 3 * (t.size + (D.ofList rl).size))
    (fun pre => D.ofList (pre ++ rl) :: S0)
    (fun pre u => u.size + (D.ofList (pre ++ rl)).size ≤ t.size + (D.ofList rl).size)
    (by
      intro pre a b h
      simp only [List.cons_append, D.ofList, D.size] at h ⊢
      omega)
    (by
      intro pre a b h
      obtain ⟨w, hw, hb⟩ := rev_step a b (D.ofList (pre ++ rl)) S0
      refine ⟨w, ?_, hb⟩
      simp only [D.size] at h
      omega)
    t [] (by simp)
  obtain ⟨w, hw, hb⟩ := key
  refine ⟨w, ?_, by simpa using hb⟩
  have h1 : t.toList.length * (7 + 3 * (t.size + (D.ofList rl).size) + 2)
      ≤ t.size * (7 + 3 * (t.size + (D.ofList rl).size) + 2) :=
    Nat.mul_le_mul_right _ (D.length_toList_le t)
  have e : 7 + 3 * (t.size + (D.ofList rl).size) + 2 = 9 + 3 * (t.size + (D.ofList rl).size) := by
    omega
  rw [e] at h1 hw
  omega

theorem rev_spec' (l rl S0 : List D) :
    ∃ w ≤ (D.ofList l).size * (9 + 3 * ((D.ofList l).size + (D.ofList rl).size)) + 1,
      Block revLoop (D.ofList l :: D.ofList rl :: S0)
        (D.n 0 :: D.ofList (l.reverse ++ rl) :: S0) w := by
  obtain ⟨w, hw, hb⟩ := rev_spec (D.ofList l) rl S0
  rw [term_ofList, D.toList_ofList] at hb
  exact ⟨w, hw, hb⟩

/-! ## 3. `sumL` -/

def sumBody : List Instr := [Instr.unpair, Instr.roll 2, Instr.pair, Instr.add, Instr.roll 1]

def sumLoop : List Instr := loopL sumBody

theorem sum_step (a b : D) (s : ℕ) (S0 : List D) :
    BL sumBody (D.p a b :: D.n s :: S0) (b :: D.n (a.toNat + s) :: S0)
      (6 + 2 * a.size + 2 * b.size + 2 * (D.n s).size + (D.n (a.toNat + s)).size) := by
  have s1 := bl_unpair a b (D.n s :: S0)
  have s2 := bl_roll 2 (S := a :: b :: D.n s :: S0) (v := D.n s) (rest := S0) rfl
  have s3 := bl_pair (D.n s) a (b :: S0)
  have s4 := (bl_add (D.p (D.n s) a) (b :: S0)).cast
    (T' := D.n (a.toNat + s) :: b :: S0) (by simp [D.fst, D.snd, D.toNat, Nat.add_comm])
  have s5 := bl_roll 1 (S := D.n (a.toNat + s) :: b :: S0) (v := b) (rest := S0) rfl
  have h := s1.append (s2.append (s3.append (s4.append s5)))
  refine h.mono ?_
  simp [topw, D.size]
  omega

theorem sum_acc_size (pre : List D) :
    (D.n (pre.map D.toNat).sum).size ≤ (pre.map D.size).sum + pre.length + 1 := by
  have h1 := size_sum_le' (pre.map D.toNat)
  have h2 : ((pre.map D.toNat).map Nat.size).sum ≤ (pre.map D.size).sum := by
    rw [List.map_map]
    exact List.sum_le_sum (fun e _ => D.size_toNat_le e)
  simp only [List.length_map] at h1
  simp only [D.size]
  omega

theorem sum_spec (t : D) (S0 : List D) :
    ∃ w ≤ t.size * (9 + 5 * t.size + 2) + 1,
      Block sumLoop (t :: D.n 0 :: S0) (t.term :: D.n (t.toList.map D.toNat).sum :: S0) w := by
  have key := loopL_gen sumBody (9 + 5 * t.size) (fun pre => D.n (pre.map D.toNat).sum :: S0)
    (fun pre u => u.size + (pre.map D.size).sum + pre.length ≤ t.size)
    (by
      intro pre a b h
      simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h ⊢
      omega)
    (by
      intro pre a b h
      obtain ⟨w, hw, hb⟩ := sum_step a b (pre.map D.toNat).sum S0
      refine ⟨w, ?_, hb⟩
      have h1 := sum_acc_size pre
      have h2 := sum_acc_size (a :: pre)
      simp only [List.map_cons, List.sum_cons, List.length_cons] at h2
      simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h h1 h2 hw ⊢
      omega)
    t [] (by simp)
  obtain ⟨w, hw, hb⟩ := key
  refine ⟨w, ?_, by simpa using hb⟩
  have h1 : t.toList.length * (9 + 5 * t.size + 2) ≤ t.size * (9 + 5 * t.size + 2) :=
    Nat.mul_le_mul_right _ (D.length_toList_le t)
  omega

def sumProg : List Instr := [Instr.zero, Instr.roll 1] ++ sumLoop ++ [Instr.drop]

theorem bs_sumL : BS sumProg (fun x => D.n (x.toList.map D.toNat).sum) := by
  refine ⟨fun x => x.size * (9 + 5 * x.size + 2) + 3 * x.size + 12, ?_, fun x r => ?_⟩
  · exact ((PolyBdd.self.mul (((PolyBdd.const 9).add ((PolyBdd.const 5).mul PolyBdd.self)).add
      (PolyBdd.const 2))).add ((PolyBdd.const 3).mul PolyBdd.self)).add (PolyBdd.const 12)
  · obtain ⟨w, hw, hb⟩ := sum_spec x r
    have z := bl_zero (x :: r)
    have r1 := bl_roll 1 (S := D.n 0 :: x :: r) (v := x) (rest := r) rfl
    have dr := bl_drop x.term (D.n (x.toList.map D.toNat).sum :: r)
    have h := ((z.append r1).append ⟨w, hw, hb⟩).append dr
    refine h.mono ?_
    have := term_size_le x
    simp [topw, D.size]
    omega

/-! ## 4. `prodL` -/

def prodBody : List Instr := [Instr.unpair, Instr.roll 2, Instr.pair, Instr.mul, Instr.roll 1]

def prodLoop : List Instr := loopL prodBody

theorem prod_step (a b : D) (s : ℕ) (S0 : List D) :
    BL prodBody (D.p a b :: D.n s :: S0) (b :: D.n (a.toNat * s) :: S0)
      (6 + 2 * a.size + 2 * b.size + 2 * (D.n s).size + (D.n (a.toNat * s)).size +
        (((D.n s).size + a.size + 1 + 1) * ((D.n s).size + a.size + 1 + 1))) := by
  have s1 := bl_unpair a b (D.n s :: S0)
  have s2 := bl_roll 2 (S := a :: b :: D.n s :: S0) (v := D.n s) (rest := S0) rfl
  have s3 := bl_pair (D.n s) a (b :: S0)
  have s4 := (bl_mul (D.p (D.n s) a) (b :: S0)).cast
    (T' := D.n (a.toNat * s) :: b :: S0) (by simp [D.fst, D.snd, D.toNat, Nat.mul_comm])
  have s5 := bl_roll 1 (S := D.n (a.toNat * s) :: b :: S0) (v := b) (rest := S0) rfl
  have h := s1.append (s2.append (s3.append (s4.append s5)))
  refine h.mono ?_
  simp [topw, D.size]
  omega

theorem prod_acc_size (pre : List D) :
    (D.n (pre.map D.toNat).prod).size ≤ (pre.map D.size).sum + 2 := by
  have h1 := size_prod_le' (pre.map D.toNat)
  have h2 : ((pre.map D.toNat).map Nat.size).sum ≤ (pre.map D.size).sum := by
    rw [List.map_map]
    exact List.sum_le_sum (fun e _ => D.size_toNat_le e)
  simp only [D.size]
  omega

theorem prod_spec (t : D) (S0 : List D) :
    ∃ w ≤ t.size * (15 + 6 * t.size + (2 * t.size + 4) * (2 * t.size + 4) + 2) + 1,
      Block prodLoop (t :: D.n 1 :: S0) (t.term :: D.n (t.toList.map D.toNat).prod :: S0) w := by
  have key := loopL_gen prodBody (15 + 6 * t.size + (2 * t.size + 4) * (2 * t.size + 4))
    (fun pre => D.n (pre.map D.toNat).prod :: S0)
    (fun pre u => u.size + (pre.map D.size).sum + pre.length ≤ t.size)
    (by
      intro pre a b h
      simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h ⊢
      omega)
    (by
      intro pre a b h
      obtain ⟨w, hw, hb⟩ := prod_step a b (pre.map D.toNat).prod S0
      refine ⟨w, ?_, hb⟩
      have h1 := prod_acc_size pre
      have h2 := prod_acc_size (a :: pre)
      simp only [List.map_cons, List.prod_cons, List.sum_cons] at h2
      have hq : (D.n (pre.map D.toNat).prod).size + a.size + 1 + 1 ≤ 2 * t.size + 4 := by
        simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h h1 ⊢
        omega
      have hm := Nat.mul_le_mul hq hq
      simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h h1 h2 hm hw ⊢
      omega)
    t [] (by simp)
  obtain ⟨w, hw, hb⟩ := key
  refine ⟨w, ?_, by simpa using hb⟩
  have h1 : t.toList.length * (15 + 6 * t.size + (2 * t.size + 4) * (2 * t.size + 4) + 2)
      ≤ t.size * (15 + 6 * t.size + (2 * t.size + 4) * (2 * t.size + 4) + 2) :=
    Nat.mul_le_mul_right _ (D.length_toList_le t)
  omega

def prodProg : List Instr := [Instr.zero, Instr.bit true, Instr.roll 1] ++ prodLoop ++ [Instr.drop]

theorem bs_prodL : BS prodProg (fun x => D.n (x.toList.map D.toNat).prod) := by
  refine ⟨fun x => x.size * (15 + 6 * x.size + (2 * x.size + 4) * (2 * x.size + 4) + 2)
      + 3 * x.size + 14, ?_, fun x r => ?_⟩
  · have hs : PolyBdd D.size fun x : D => 2 * x.size + 4 :=
      ((PolyBdd.const 2).mul PolyBdd.self).add (PolyBdd.const 4)
    exact ((PolyBdd.self.mul (((((PolyBdd.const 15).add ((PolyBdd.const 6).mul PolyBdd.self)).add
      (hs.mul hs)).add (PolyBdd.const 2)))).add ((PolyBdd.const 3).mul PolyBdd.self)).add
        (PolyBdd.const 14)
  · obtain ⟨w, hw, hb⟩ := prod_spec x r
    have z := bl_zero (x :: r)
    have b1 := bl_bit true 0 (x :: r)
    have r1 := bl_roll 1 (S := D.n (Nat.bit true 0) :: x :: r) (v := x) (rest := r) rfl
    have dr := bl_drop x.term (D.n (x.toList.map D.toNat).prod :: r)
    have hb' : Block prodLoop (x :: D.n (Nat.bit true 0) :: r)
        (x.term :: D.n (x.toList.map D.toNat).prod :: r) w := by
      have e : Nat.bit true 0 = 1 := by decide
      rw [e]; exact hb
    have h := (((z.append b1).append r1).append ⟨w, hw, hb'⟩).append dr
    refine h.mono ?_
    have := term_size_le x
    simp [topw, D.size]
    omega

/-! ## 5. `mapP` -/

def mapBody (H : List Instr) : List Instr :=
  [Instr.unpair, Instr.dup 3, Instr.pair] ++ H ++
    [Instr.roll 2, Instr.roll 1, Instr.pair, Instr.roll 1]

theorem map_step {H : List Instr} {f : D → D} {Wf : D → ℕ}
    (hf : ∀ (y : D) (r : List D), BL H (y :: r) (f y :: r) (Wf y))
    (k e t' acc : D) (S0 : List D) :
    BL (mapBody H) (D.p e t' :: acc :: k :: S0) (t' :: D.p (f (D.p k e)) acc :: k :: S0)
      (9 + e.size + 3 * t'.size + 4 * acc.size + k.size + 3 * (f (D.p k e)).size
        + Wf (D.p k e)) := by
  have s1 := bl_unpair e t' (acc :: k :: S0)
  have s2 := bl_dup 3 (S := e :: t' :: acc :: k :: S0) (v := k) (rest := S0) rfl
  have s3 := bl_pair k e (t' :: acc :: k :: S0)
  have s4 := hf (D.p k e) (t' :: acc :: k :: S0)
  have s5 := bl_roll 2 (S := f (D.p k e) :: t' :: acc :: k :: S0) (v := acc) (rest := k :: S0) rfl
  have s6 := bl_roll 1 (S := acc :: f (D.p k e) :: t' :: k :: S0) (v := f (D.p k e))
    (rest := t' :: k :: S0) rfl
  have s7 := bl_pair (f (D.p k e)) acc (t' :: k :: S0)
  have s8 := bl_roll 1 (S := D.p (f (D.p k e)) acc :: t' :: k :: S0) (v := t') (rest := k :: S0) rfl
  have h := ((s1.append (s2.append s3)).append s4).append (s5.append (s6.append (s7.append s8)))
  refine h.mono ?_
  simp [topw, D.size]
  omega

theorem map_acc_size (Φ : D → D) (pre : List D) (Bf S : ℕ) (h : ∀ e ∈ pre, (Φ e).size ≤ Bf)
    (hl : pre.length ≤ S) : (D.ofList (pre.map Φ)).size ≤ S * (Bf + 1) + 1 := by
  have h1 := D.size_ofList_le (pre.map Φ) Bf (by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact h e' he')
  simp only [List.length_map] at h1
  have h2 : pre.length * (Bf + 1) ≤ S * (Bf + 1) := Nat.mul_le_mul_right _ hl
  omega

theorem map_loop {H : List Instr} {f : D → D} {Wf : D → ℕ}
    (hf : ∀ (y : D) (r : List D), BL H (y :: r) (f y :: r) (Wf y))
    (k L : D) (S0 : List D) (S Bf Bw A : ℕ)
    (hLS : L.size ≤ S) (hkS : k.size ≤ S)
    (hBf : ∀ e ∈ L.toList, (f (D.p k e)).size ≤ Bf)
    (hBw : ∀ e ∈ L.toList, Wf (D.p k e) ≤ Bw)
    (hA : S * (Bf + 1) + 1 ≤ A) :
    ∃ w ≤ S * (10 + 5 * S + 4 * A + 3 * Bf + Bw + 2) + 1,
      Block (loopL (mapBody H)) (L :: D.n 0 :: k :: S0)
        (L.term :: D.ofList ((L.toList.map fun e => f (D.p k e)).reverse) :: k :: S0) w := by
  have key := loopL_gen (mapBody H) (10 + 5 * S + 4 * A + 3 * Bf + Bw)
    (fun pre => D.ofList (pre.map fun e => f (D.p k e)) :: k :: S0)
    (fun pre u => pre.reverse ++ u.toList = L.toList ∧
      u.size + (pre.map D.size).sum + pre.length ≤ L.size)
    (by
      intro pre a b h
      obtain ⟨h1, h2⟩ := h
      refine ⟨by simpa [D.toList] using h1, ?_⟩
      simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
      omega)
    (by
      intro pre a b h
      obtain ⟨h1, h2⟩ := h
      have ha : a ∈ L.toList := by rw [← h1]; simp [D.toList]
      have hpre : ∀ e ∈ pre, e ∈ L.toList := by
        intro e he; rw [← h1]; simp [he]
      have hacc := map_acc_size (fun e => f (D.p k e)) pre Bf S
        (fun e he => hBf e (hpre e he)) (by simp only [D.size] at h2; omega)
      obtain ⟨w, hw, hb⟩ := map_step hf k a b (D.ofList (pre.map fun e => f (D.p k e))) S0
      refine ⟨w, ?_, hb⟩
      have hea : a.size ≤ L.size := D.size_le_of_mem_toList ha
      have hf1 := hBf a ha
      have hw1 := hBw a ha
      simp only [D.size] at h2
      omega)
    L [] (by simp)
  obtain ⟨w, hw, hb⟩ := key
  refine ⟨w, ?_, by simpa using hb⟩
  have h1 : L.toList.length * (10 + 5 * S + 4 * A + 3 * Bf + Bw + 2)
      ≤ S * (10 + 5 * S + 4 * A + 3 * Bf + Bw + 2) :=
    Nat.mul_le_mul_right _ ((D.length_toList_le L).trans hLS)
  omega

/-- Weight bound pieces for the compiled `mapP`. -/
def mapA (s Bf : ℕ) : ℕ := s * (Bf + 1) + 1

def mapM (s Bf Bw : ℕ) : ℕ := 10 + 5 * s + 4 * mapA s Bf + 3 * Bf + Bw

def mapW (s Bf Bw : ℕ) : ℕ :=
  40 + 10 * s + 4 * mapA s Bf + s * (mapM s Bf Bw + 2) + mapA s Bf * (12 + 3 * mapA s Bf)

theorem polyBdd_mapW {Bf Bw : D → ℕ} (hBf : PolyBdd D.size Bf) (hBw : PolyBdd D.size Bw) :
    PolyBdd D.size fun x => mapW x.size (Bf x) (Bw x) := by
  have hA : PolyBdd D.size fun x : D => mapA x.size (Bf x) :=
    (PolyBdd.self.mul (hBf.add (PolyBdd.const 1))).add (PolyBdd.const 1)
  have hM : PolyBdd D.size fun x : D => mapM x.size (Bf x) (Bw x) :=
    ((((PolyBdd.const 10).add ((PolyBdd.const 5).mul PolyBdd.self)).add
      ((PolyBdd.const 4).mul hA)).add ((PolyBdd.const 3).mul hBf)).add hBw
  exact ((((PolyBdd.const 40).add ((PolyBdd.const 10).mul PolyBdd.self)).add
    ((PolyBdd.const 4).mul hA)).add (PolyBdd.self.mul (hM.add (PolyBdd.const 2)))).add
      (hA.mul ((PolyBdd.const 12).add ((PolyBdd.const 3).mul hA)))

def mapPairProg (H : List Instr) : List Instr :=
  [Instr.unpair, Instr.roll 1, Instr.zero, Instr.roll 1] ++ loopL (mapBody H) ++
    [Instr.drop, Instr.zero, Instr.roll 1] ++ revLoop ++ [Instr.drop, Instr.roll 1, Instr.drop]

def mapProg (H : List Instr) : List Instr :=
  caseLP [Instr.drop, Instr.zero] (mapPairProg H)

theorem bs_mapP {H : List Instr} {f : D → D} (hH : BS H f) (hpt : PT f) :
    BS (mapProg H) (fun x => D.ofList (x.snd.toList.map fun e => f (D.p x.fst e))) := by
  obtain ⟨Wf, ⟨cw, hcw⟩, hf⟩ := hH
  obtain ⟨cf, hcf⟩ := hpt.size_le
  refine ⟨fun x => mapW x.size ((x.size + cf) ^ cf) ((x.size + cw) ^ cw) + 1, ?_, fun x r => ?_⟩
  · exact (polyBdd_mapW (PolyBdd.pw cf) (PolyBdd.pw cw)).add (PolyBdd.const 1)
  · cases x with
    | n a =>
      have hL : Block [Instr.drop, Instr.zero] [D.n a] [D.n 0] (1 + (D.n a).size + 1) :=
        Block.cons (S1 := []) rfl (Block.single rfl)
      have hL' : Block [Instr.drop, Instr.zero] (D.n a :: r) (D.n 0 :: r) (1 + (D.n a).size + 1) :=
        hL.frame r
      refine ⟨1 + (1 + (D.n a).size + 1) + 1, ?_, ?_⟩
      · simp only [mapW, mapM, mapA]
        omega
      · have := caseLP_leaf (P := mapPairProg H) hL'
        simpa [D.snd, D.toList, D.ofList] using this
    | p k L =>
      dsimp only
      obtain ⟨s, hs⟩ : ∃ s, s = (D.p k L).size := ⟨_, rfl⟩
      have hpe : ∀ e ∈ L.toList, (D.p k e).size ≤ s := by
        intro e he
        have := size_pair_snd_le (x := D.p k L) (e := e) he
        rw [hs]; simpa [D.fst] using this
      have hLs : L.size ≤ s := by rw [hs]; simp [D.size]; omega
      have hks : k.size ≤ s := by rw [hs]; simp [D.size]; omega
      rw [← hs]
      obtain ⟨Bf, hBfd⟩ : ∃ Bf, Bf = (s + cf) ^ cf := ⟨_, rfl⟩
      obtain ⟨Bw, hBwd⟩ : ∃ Bw, Bw = (s + cw) ^ cw := ⟨_, rfl⟩
      rw [← hBfd, ← hBwd]
      have hBf : ∀ e ∈ L.toList, (f (D.p k e)).size ≤ Bf := fun e he => by
        rw [hBfd]
        exact (hcf _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hpe e he) cf) cf)
      have hBw : ∀ e ∈ L.toList, Wf (D.p k e) ≤ Bw := fun e he => by
        rw [hBwd]
        exact (hcw _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hpe e he) cw) cw)
      obtain ⟨wl, hwl, hbl⟩ := map_loop hf k L r s Bf Bw (mapA s Bf) hLs hks hBf hBw
        (by unfold mapA; exact le_rfl)
      have hlen : L.toList.length ≤ s := (D.length_toList_le L).trans hLs
      have hacc : (D.ofList ((L.toList.map fun e => f (D.p k e)).reverse)).size ≤ mapA s Bf := by
        have := map_acc_size (fun e => f (D.p k e)) L.toList.reverse Bf s
          (fun e he => hBf e (List.mem_reverse.1 he)) (by simpa using hlen)
        rw [List.map_reverse] at this
        exact this
      have hres : (D.ofList (L.toList.map fun e => f (D.p k e))).size ≤ mapA s Bf :=
        map_acc_size (fun e => f (D.p k e)) L.toList Bf s hBf hlen
      obtain ⟨wr, hwr, hbr⟩ := rev_spec' (L.toList.map fun e => f (D.p k e)).reverse [] (k :: r)
      rw [List.reverse_reverse, List.append_nil] at hbr
      have hrev : wr ≤ mapA s Bf * (12 + 3 * mapA s Bf) + 1 := by
        have h1 := Nat.mul_le_mul hacc (show 9 + 3 * ((D.ofList
          ((L.toList.map fun e => f (D.p k e)).reverse)).size + (D.ofList ([] : List D)).size)
            ≤ 12 + 3 * mapA s Bf by simp [D.ofList, D.size]; omega)
        omega
      have c1 := bl_unpair k L r
      have c2 := bl_roll 1 (S := k :: L :: r) (v := L) (rest := r) rfl
      have c3 := bl_zero (L :: k :: r)
      have c4 := bl_roll 1 (S := D.n 0 :: L :: k :: r) (v := L) (rest := k :: r) rfl
      have lp : BL (loopL (mapBody H)) (L :: D.n 0 :: k :: r)
          (L.term :: D.ofList ((L.toList.map fun e => f (D.p k e)).reverse) :: k :: r) wl :=
        ⟨wl, le_rfl, hbl⟩
      have c5 := bl_drop L.term (D.ofList ((L.toList.map fun e => f (D.p k e)).reverse) :: k :: r)
      have c6 := bl_zero (D.ofList ((L.toList.map fun e => f (D.p k e)).reverse) :: k :: r)
      have c7 := bl_roll 1 (S := D.n 0 :: D.ofList ((L.toList.map fun e => f (D.p k e)).reverse)
        :: k :: r) (v := D.ofList ((L.toList.map fun e => f (D.p k e)).reverse)) (rest := k :: r) rfl
      have rv : BL revLoop (D.ofList ((L.toList.map fun e => f (D.p k e)).reverse) :: D.n 0 :: k :: r)
          (D.n 0 :: D.ofList (L.toList.map fun e => f (D.p k e)) :: k :: r) wr :=
        ⟨wr, le_rfl, hbr⟩
      have c8 := bl_drop (D.n 0) (D.ofList (L.toList.map fun e => f (D.p k e)) :: k :: r)
      have c9 := bl_roll 1 (S := D.ofList (L.toList.map fun e => f (D.p k e)) :: k :: r)
        (v := k) (rest := r) rfl
      have c10 := bl_drop k (D.ofList (L.toList.map fun e => f (D.p k e)) :: r)
      have full := (((((c1.append c2).append c3).append c4).append lp).append
        ((c5.append c6).append c7)).append rv |>.append ((c8.append c9).append c10)
      obtain ⟨w, hw, hb⟩ := full
      refine ⟨1 + w, ?_, caseLP_pair hb⟩
      have hts := term_size_le L
      have hM : mapM s Bf Bw = 10 + 5 * s + 4 * mapA s Bf + 3 * Bf + Bw := rfl
      unfold mapW
      rw [hM]
      simp [topw, D.size] at hw
      omega

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.rev_spec
#print axioms LonelyCx.BSM.bs_sumL
#print axioms LonelyCx.BSM.bs_prodL
#print axioms LonelyCx.BSM.bs_mapP
