/-
# BSM list loops (Stage II-a, block 2, part 3): `joinL` and `enumL`

STATUS: stack machine over binary trees; not Turing machines; Turing-machine soundness not formalised.

Imports `CxBSM3b` (reversal loop, `loopL_gen`).

What this file does.
* `joinProg`, `bs_joinL`: an outer loop over the items of the argument; each round runs the reversal
  loop of block part 2 on the item, pushing its entries onto a reversed accumulator; at the end the
  accumulator is reversed.  The accumulator after processing the reversed prefix `pre` is
  `ofList ((pre.map fun e => e.toList.reverse).flatten)`.
* `enumProg`, `bs_enumL`: a loop that carries a counter leaf and a reversed accumulator of pairs
  `p (n i) d`; the counter is incremented with `add`; at the end the accumulator is reversed.
  The accumulator after the reversed prefix `pre` is `ofList ((enumAux 0 pre.reverse).reverse)`.

What is not done.  Nothing here mentions a Turing machine; weights are a definition.
-/
import LRSpectrumFull.CxBSM3b

set_option linter.unusedSimpArgs false

namespace LonelyCx
namespace BSM

/-! ## 1. `joinL` -/

theorem len_le_sum_size (m : List D) : m.length ≤ (m.map D.size).sum := by
  induction m with
  | nil => simp
  | cons a l ih =>
    have := D.size_pos a
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem flat_sum_le (pre : List D) :
    (((pre.map fun e => e.toList.reverse).flatten).map D.size).sum ≤ (pre.map D.size).sum := by
  induction pre with
  | nil => simp
  | cons a l ih =>
    have := D.sum_size_toList_le a
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons,
      List.map_reverse, List.sum_reverse]
    omega

theorem flat_size (pre : List D) :
    (D.ofList ((pre.map fun e => e.toList.reverse).flatten)).size ≤ 2 * (pre.map D.size).sum + 1 := by
  rw [D.size_ofList]
  have h1 := flat_sum_le pre
  have h2 := len_le_sum_size ((pre.map fun e => e.toList.reverse).flatten)
  omega

theorem flat_rev (l : List D) :
    ((l.reverse.map fun e => e.toList.reverse).flatten) = ((l.map D.toList).flatten).reverse := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.reverse_cons, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append, ih]

def joinBody : List Instr :=
  [Instr.unpair, Instr.roll 2, Instr.roll 1] ++ revLoop ++ [Instr.drop, Instr.roll 1]

theorem join_step (e t' : D) (accl : List D) (S0 : List D) :
    BL joinBody (D.p e t' :: D.ofList accl :: S0) (t' :: D.ofList (e.toList.reverse ++ accl) :: S0)
      (7 + 3 * e.size + 2 * t'.size + 2 * (D.ofList accl).size
        + (D.ofList (e.toList.reverse ++ accl)).size
        + e.size * (9 + 3 * (e.size + (D.ofList accl).size))) := by
  have u := bl_unpair e t' (D.ofList accl :: S0)
  have r2 := bl_roll 2 (S := e :: t' :: D.ofList accl :: S0) (v := D.ofList accl) (rest := S0) rfl
  have r1 := bl_roll 1 (S := D.ofList accl :: e :: t' :: S0) (v := e) (rest := t' :: S0) rfl
  obtain ⟨wr, hwr, hbr⟩ := rev_spec e accl (t' :: S0)
  have rv : BL revLoop (e :: D.ofList accl :: t' :: S0)
      (e.term :: D.ofList (e.toList.reverse ++ accl) :: t' :: S0)
      (e.size * (9 + 3 * (e.size + (D.ofList accl).size)) + 1) := ⟨wr, hwr, hbr⟩
  have d := bl_drop e.term (D.ofList (e.toList.reverse ++ accl) :: t' :: S0)
  have r3 := bl_roll 1 (S := D.ofList (e.toList.reverse ++ accl) :: t' :: S0) (v := t')
    (rest := S0) rfl
  have h := (u.append (r2.append r1)).append rv |>.append (d.append r3)
  refine h.mono ?_
  have := term_size_le e
  simp [topw]
  omega

def joinM (s : ℕ) : ℕ := 14 + 12 * s + s * (12 + 9 * s)

theorem join_loop (x : D) (S0 : List D) :
    ∃ w ≤ x.size * (joinM x.size + 2) + 1,
      Block (loopL joinBody) (x :: D.ofList [] :: S0)
        (x.term :: D.ofList ((x.toList.map D.toList).flatten.reverse) :: S0) w := by
  have key := loopL_gen joinBody (joinM x.size)
    (fun pre => D.ofList ((pre.map fun e => e.toList.reverse).flatten) :: S0)
    (fun pre u => u.size + (pre.map D.size).sum + pre.length ≤ x.size)
    (by
      intro pre a b h
      simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h ⊢
      omega)
    (by
      intro pre a b h
      obtain ⟨w, hw, hb⟩ := join_step a b ((pre.map fun e => e.toList.reverse).flatten) S0
      refine ⟨w, ?_, ?_⟩
      · have h1 := flat_size pre
        have h2 := flat_size (a :: pre)
        simp only [List.map_cons, List.flatten_cons, List.sum_cons] at h2
        simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h h1 h2 ⊢
        have hP := Nat.mul_le_mul (show a.size ≤ x.size by omega)
          (show 9 + 3 * (a.size + (D.ofList ((pre.map fun e => e.toList.reverse).flatten)).size)
            ≤ 12 + 9 * x.size by omega)
        unfold joinM
        simp only [D.size] at hw hP ⊢
        omega
      · exact hb)
    x [] (by simp)
  obtain ⟨w, hw, hb⟩ := key
  refine ⟨w, ?_, ?_⟩
  · have h1 : x.toList.length * (joinM x.size + 2) ≤ x.size * (joinM x.size + 2) :=
      Nat.mul_le_mul_right _ (D.length_toList_le x)
    omega
  · have e := flat_rev x.toList
    simp only [List.append_nil] at hb
    rw [e] at hb
    exact hb

def joinProg : List Instr :=
  [Instr.zero, Instr.roll 1] ++ loopL joinBody ++ [Instr.drop, Instr.zero, Instr.roll 1] ++
    revLoop ++ [Instr.drop]

def joinW (s : ℕ) : ℕ := 40 + 10 * s + s * (joinM s + 2) + (2 * s + 1) * (15 + 6 * s)

theorem polyBdd_joinW : PolyBdd D.size fun x : D => joinW x.size := by
  have hM : PolyBdd D.size fun x : D => joinM x.size :=
    ((PolyBdd.const 14).add ((PolyBdd.const 12).mul PolyBdd.self)).add
      (PolyBdd.self.mul ((PolyBdd.const 12).add ((PolyBdd.const 9).mul PolyBdd.self)))
  have h2 : PolyBdd D.size fun x : D => 2 * x.size + 1 :=
    ((PolyBdd.const 2).mul PolyBdd.self).add (PolyBdd.const 1)
  exact ((((PolyBdd.const 40).add ((PolyBdd.const 10).mul PolyBdd.self))).add
    (PolyBdd.self.mul (hM.add (PolyBdd.const 2)))).add
      (h2.mul ((PolyBdd.const 15).add ((PolyBdd.const 6).mul PolyBdd.self)))

theorem bs_joinL : BS joinProg (fun x => D.ofList (x.toList.map D.toList).flatten) := by
  refine ⟨fun x => joinW x.size, polyBdd_joinW, fun x r => ?_⟩
  obtain ⟨wl, hwl, hbl⟩ := join_loop x r
  have z := bl_zero (x :: r)
  have r1 := bl_roll 1 (S := D.n 0 :: x :: r) (v := x) (rest := r) rfl
  have lp : BL (loopL joinBody) (x :: D.ofList [] :: r)
      (x.term :: D.ofList ((x.toList.map D.toList).flatten.reverse) :: r) wl := ⟨wl, le_rfl, hbl⟩
  have c5 := bl_drop x.term (D.ofList ((x.toList.map D.toList).flatten.reverse) :: r)
  have c6 := bl_zero (D.ofList ((x.toList.map D.toList).flatten.reverse) :: r)
  have c7 := bl_roll 1 (S := D.n 0 :: D.ofList ((x.toList.map D.toList).flatten.reverse) :: r)
    (v := D.ofList ((x.toList.map D.toList).flatten.reverse)) (rest := r) rfl
  obtain ⟨wr, hwr, hbr⟩ := rev_spec' ((x.toList.map D.toList).flatten.reverse) [] r
  rw [List.reverse_reverse, List.append_nil] at hbr
  have rv : BL revLoop (D.ofList ((x.toList.map D.toList).flatten.reverse) :: D.n 0 :: r)
      (D.n 0 :: D.ofList ((x.toList.map D.toList).flatten) :: r) wr := ⟨wr, le_rfl, hbr⟩
  have c8 := bl_drop (D.n 0) (D.ofList ((x.toList.map D.toList).flatten) :: r)
  have full := ((((z.append r1).append lp).append ((c5.append c6).append c7)).append rv).append c8
  refine full.mono ?_
  -- size of the reversed accumulator
  have hacc : (D.ofList ((x.toList.map D.toList).flatten.reverse)).size ≤ 2 * x.size + 1 := by
    have := flat_size x.toList.reverse
    rw [flat_rev] at this
    have h2 : (x.toList.reverse.map D.size).sum ≤ x.size := by
      rw [List.map_reverse, List.sum_reverse]; exact D.sum_size_toList_le x
    omega
  have hrev : wr ≤ (2 * x.size + 1) * (15 + 6 * x.size) + 1 := by
    have h1 := Nat.mul_le_mul hacc (show 9 + 3 * ((D.ofList
      ((x.toList.map D.toList).flatten.reverse)).size + (D.ofList ([] : List D)).size)
        ≤ 15 + 6 * x.size by simp [D.ofList, D.size]; omega)
    omega
  have hM : joinM x.size = 14 + 12 * x.size + x.size * (12 + 9 * x.size) := rfl
  have hts := term_size_le x
  dsimp only
  unfold joinW
  rw [hM] at hwl ⊢
  simp [topw, D.size] at hrev ⊢
  omega

/-! ## 2. `enumL` -/

def enumRev (pre : List D) : List D := (D.enumAux 0 pre.reverse).reverse

theorem enumAux_append (l1 l2 : List D) (i : ℕ) :
    D.enumAux i (l1 ++ l2) = D.enumAux i l1 ++ D.enumAux (i + l1.length) l2 := by
  induction l1 generalizing i with
  | nil => simp [D.enumAux]
  | cons a l ih =>
    simp only [List.cons_append, D.enumAux, List.length_cons, ih]
    have : i + 1 + l.length = i + (l.length + 1) := by omega
    rw [this]

theorem enumAux_length (l : List D) (i : ℕ) : (D.enumAux i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp [D.enumAux, ih]

theorem enumRev_cons (pre : List D) (a : D) :
    enumRev (a :: pre) = D.p (D.n pre.length) a :: enumRev pre := by
  unfold enumRev
  rw [List.reverse_cons, enumAux_append]
  simp [D.enumAux, List.length_reverse]

theorem enumAux_mem_size (l : List D) (B : ℕ) (hl : ∀ d ∈ l, d.size ≤ B) :
    ∀ (j : ℕ), ∀ e ∈ D.enumAux j l, e.size ≤ j + l.length + B + 2 := by
  induction l with
  | nil => intro j e he; simp [D.enumAux] at he
  | cons d l ih =>
    intro j e he
    simp only [D.enumAux, List.mem_cons] at he
    rcases he with rfl | he
    · have h1 := hl d (by simp)
      have h2 := size_le_self' j
      simp only [D.size, List.length_cons]
      omega
    · have := ih (fun x hx => hl x (by simp [hx])) (j + 1) e he
      simp only [List.length_cons]
      omega

def enumBody : List Instr :=
  [Instr.unpair, Instr.dup 2, Instr.pair, Instr.roll 3, Instr.roll 1, Instr.pair, Instr.roll 2,
    Instr.roll 2, Instr.roll 1, Instr.zero, Instr.bit true, Instr.pair, Instr.add, Instr.roll 1]

theorem enum_step (d t' acc : D) (j : ℕ) (S0 : List D) :
    BL enumBody (D.p d t' :: D.n j :: acc :: S0)
      (t' :: D.n (j + 1) :: D.p (D.p (D.n j) d) acc :: S0)
      (40 + 5 * d.size + 6 * t'.size + 10 * (D.n j).size + 4 * acc.size
        + (D.n (j + 1)).size) := by
  have s1 := bl_unpair d t' (D.n j :: acc :: S0)
  have s2 := bl_dup 2 (S := d :: t' :: D.n j :: acc :: S0) (v := D.n j) (rest := acc :: S0) rfl
  have s3 := bl_pair (D.n j) d (t' :: D.n j :: acc :: S0)
  have s4 := bl_roll 3 (S := D.p (D.n j) d :: t' :: D.n j :: acc :: S0) (v := acc) (rest := S0) rfl
  have s5 := bl_roll 1 (S := acc :: D.p (D.n j) d :: t' :: D.n j :: S0) (v := D.p (D.n j) d)
    (rest := t' :: D.n j :: S0) rfl
  have s6 := bl_pair (D.p (D.n j) d) acc (t' :: D.n j :: S0)
  have s7 := bl_roll 2 (S := D.p (D.p (D.n j) d) acc :: t' :: D.n j :: S0) (v := D.n j)
    (rest := S0) rfl
  have s8 := bl_roll 2 (S := D.n j :: D.p (D.p (D.n j) d) acc :: t' :: S0) (v := t')
    (rest := S0) rfl
  have s9 := bl_roll 1 (S := t' :: D.n j :: D.p (D.p (D.n j) d) acc :: S0) (v := D.n j)
    (rest := D.p (D.p (D.n j) d) acc :: S0) rfl
  have s10 := bl_zero (D.n j :: t' :: D.p (D.p (D.n j) d) acc :: S0)
  have s11 := bl_bit true 0 (D.n j :: t' :: D.p (D.p (D.n j) d) acc :: S0)
  have s12 := bl_pair (D.n (Nat.bit true 0)) (D.n j) (t' :: D.p (D.p (D.n j) d) acc :: S0)
  have s13 := (bl_add (D.p (D.n (Nat.bit true 0)) (D.n j)) (t' :: D.p (D.p (D.n j) d) acc :: S0)).cast
    (T' := D.n (j + 1) :: t' :: D.p (D.p (D.n j) d) acc :: S0)
    (by simp [D.fst, D.snd, D.toNat, Nat.add_comm, Nat.bit])
  have s14 := bl_roll 1 (S := D.n (j + 1) :: t' :: D.p (D.p (D.n j) d) acc :: S0) (v := t')
    (rest := D.p (D.p (D.n j) d) acc :: S0) rfl
  have hA := s1.append (s2.append s3)
  have hB := s4.append (s5.append s6)
  have hC := s7.append (s8.append s9)
  have hD := s10.append (s11.append s12)
  have hE := s13.append s14
  have h := hA.append (hB.append (hC.append (hD.append hE)))
  refine h.mono ?_
  simp [topw, D.size, Nat.bit]
  omega

def enumA (s : ℕ) : ℕ := s * (2 * s + 3) + 1

def enumM (s : ℕ) : ℕ := 52 + 22 * s + 4 * enumA s

theorem enum_loop (x : D) (S0 : List D) :
    ∃ w ≤ x.size * (enumM x.size + 2) + 1,
      Block (loopL enumBody) (x :: D.n 0 :: D.ofList [] :: S0)
        (x.term :: D.n x.toList.length :: D.ofList ((D.enumAux 0 x.toList).reverse) :: S0) w := by
  have key := loopL_gen enumBody (enumM x.size)
    (fun pre => D.n pre.length :: D.ofList (enumRev pre) :: S0)
    (fun pre u => pre.reverse ++ u.toList = x.toList ∧
      u.size + (pre.map D.size).sum + pre.length ≤ x.size)
    (by
      intro pre a b h
      obtain ⟨h1, h2⟩ := h
      refine ⟨by simpa [D.toList] using h1, ?_⟩
      simp only [D.size, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
      omega)
    (by
      intro pre a b h
      obtain ⟨h1, h2⟩ := h
      have ha : a ∈ x.toList := by rw [← h1]; simp [D.toList]
      have hpre : ∀ e ∈ pre, e ∈ x.toList := by
        intro e he; rw [← h1]; simp [he]
      have hea : a.size ≤ x.size := D.size_le_of_mem_toList ha
      have hlen : pre.length ≤ x.size := by simp only [D.size] at h2; omega
      -- size of the accumulator
      have hacc : (D.ofList (enumRev pre)).size ≤ enumA x.size := by
        have hs : ∀ e ∈ enumRev pre, e.size ≤ 2 * x.size + 2 := by
          intro e he
          unfold enumRev at he
          rw [List.mem_reverse] at he
          have := enumAux_mem_size pre.reverse x.size
            (fun d hd => D.size_le_of_mem_toList (hpre d (List.mem_reverse.1 hd))) 0 e he
          simp only [List.length_reverse] at this
          omega
        have h3 := D.size_ofList_le (enumRev pre) (2 * x.size + 2) hs
        have hl : (enumRev pre).length = pre.length := by
          unfold enumRev; simp [enumAux_length]
        rw [hl] at h3
        have h4 : pre.length * (2 * x.size + 2 + 1) ≤ x.size * (2 * x.size + 3) :=
          Nat.mul_le_mul hlen (by omega)
        unfold enumA
        omega
      have hI := size_le_self' pre.length
      have hI2 := size_le_self' (pre.length + 1)
      have e1 := enum_step a b (D.ofList (enumRev pre)) pre.length S0
      obtain ⟨w, hw, hb⟩ := e1
      refine ⟨w, ?_, ?_⟩
      · simp only [D.size] at h2 hw ⊢
        unfold enumM
        omega
      · have e := enumRev_cons pre a
        show Block enumBody _ (b :: D.n (a :: pre).length :: D.ofList (enumRev (a :: pre)) :: S0) w
        rw [e]
        exact hb)
    x [] ⟨by simp, by simp⟩
  obtain ⟨w, hw, hb⟩ := key
  refine ⟨w, ?_, ?_⟩
  · have h1 : x.toList.length * (enumM x.size + 2) ≤ x.size * (enumM x.size + 2) :=
      Nat.mul_le_mul_right _ (D.length_toList_le x)
    omega
  · have e : enumRev (x.toList.reverse ++ []) = (D.enumAux 0 x.toList).reverse := by
      simp [enumRev]
    simp only [List.append_nil, List.length_reverse] at hb
    have e2 : enumRev x.toList.reverse = (D.enumAux 0 x.toList).reverse := by
      simp [enumRev]
    rw [e2] at hb
    exact hb

def enumProg : List Instr :=
  [Instr.zero, Instr.roll 1, Instr.zero, Instr.roll 1] ++ loopL enumBody ++
    [Instr.drop, Instr.drop, Instr.zero, Instr.roll 1] ++ revLoop ++ [Instr.drop]

def enumW (s : ℕ) : ℕ :=
  60 + 10 * s + 4 * enumA s + s * (enumM s + 2) + enumA s * (12 + 3 * enumA s)

theorem polyBdd_enumW : PolyBdd D.size fun x : D => enumW x.size := by
  have hA : PolyBdd D.size fun x : D => enumA x.size :=
    (PolyBdd.self.mul (((PolyBdd.const 2).mul PolyBdd.self).add (PolyBdd.const 3))).add
      (PolyBdd.const 1)
  have hM : PolyBdd D.size fun x : D => enumM x.size :=
    (((PolyBdd.const 52).add ((PolyBdd.const 22).mul PolyBdd.self))).add ((PolyBdd.const 4).mul hA)
  exact (((((PolyBdd.const 60).add ((PolyBdd.const 10).mul PolyBdd.self))).add
    ((PolyBdd.const 4).mul hA)).add
    (PolyBdd.self.mul (hM.add (PolyBdd.const 2)))).add
      (hA.mul ((PolyBdd.const 12).add ((PolyBdd.const 3).mul hA)))

theorem bs_enumL : BS enumProg (fun x => D.ofList (D.enumAux 0 x.toList)) := by
  refine ⟨fun x => enumW x.size, polyBdd_enumW, fun x r => ?_⟩
  obtain ⟨wl, hwl, hbl⟩ := enum_loop x r
  have z1 := bl_zero (x :: r)
  have r1 := bl_roll 1 (S := D.n 0 :: x :: r) (v := x) (rest := r) rfl
  have z2 := bl_zero (x :: D.n 0 :: r)
  have r2 := bl_roll 1 (S := D.n 0 :: x :: D.n 0 :: r) (v := x) (rest := D.n 0 :: r) rfl
  have lp : BL (loopL enumBody) (x :: D.n 0 :: D.ofList [] :: r)
      (x.term :: D.n x.toList.length :: D.ofList ((D.enumAux 0 x.toList).reverse) :: r) wl :=
    ⟨wl, le_rfl, hbl⟩
  have c5 := bl_drop x.term (D.n x.toList.length :: D.ofList ((D.enumAux 0 x.toList).reverse) :: r)
  have c6 := bl_drop (D.n x.toList.length) (D.ofList ((D.enumAux 0 x.toList).reverse) :: r)
  have c7 := bl_zero (D.ofList ((D.enumAux 0 x.toList).reverse) :: r)
  have c8 := bl_roll 1 (S := D.n 0 :: D.ofList ((D.enumAux 0 x.toList).reverse) :: r)
    (v := D.ofList ((D.enumAux 0 x.toList).reverse)) (rest := r) rfl
  obtain ⟨wr, hwr, hbr⟩ := rev_spec' ((D.enumAux 0 x.toList).reverse) [] r
  rw [List.reverse_reverse, List.append_nil] at hbr
  have rv : BL revLoop (D.ofList ((D.enumAux 0 x.toList).reverse) :: D.n 0 :: r)
      (D.n 0 :: D.ofList (D.enumAux 0 x.toList) :: r) wr := ⟨wr, le_rfl, hbr⟩
  have c9 := bl_drop (D.n 0) (D.ofList (D.enumAux 0 x.toList) :: r)
  have full := ((((((z1.append r1).append z2).append r2).append lp).append
    (((c5.append c6).append c7).append c8)).append rv).append c9
  refine full.mono ?_
  have hacc : (D.ofList ((D.enumAux 0 x.toList).reverse)).size ≤ enumA x.size := by
    have hs : ∀ e ∈ (D.enumAux 0 x.toList).reverse, e.size ≤ 2 * x.size + 2 := by
      intro e he
      rw [List.mem_reverse] at he
      have := enumAux_mem_size x.toList x.size (fun d hd => D.size_le_of_mem_toList hd) 0 e he
      have h2 := D.length_toList_le x
      omega
    have h3 := D.size_ofList_le _ (2 * x.size + 2) hs
    simp only [List.length_reverse, enumAux_length] at h3
    have h4 : x.toList.length * (2 * x.size + 2 + 1) ≤ x.size * (2 * x.size + 3) :=
      Nat.mul_le_mul (D.length_toList_le x) (by omega)
    unfold enumA
    omega
  have hrev : wr ≤ enumA x.size * (12 + 3 * enumA x.size) + 1 := by
    have h1 := Nat.mul_le_mul hacc (show 9 + 3 * ((D.ofList
      ((D.enumAux 0 x.toList).reverse)).size + (D.ofList ([] : List D)).size)
        ≤ 12 + 3 * enumA x.size by simp [D.ofList, D.size]; omega)
    omega
  have hts := term_size_le x
  have hlen := D.length_toList_le x
  have hI := size_le_self' x.toList.length
  have hAg : enumA x.size ≤ enumA x.size * (12 + 3 * enumA x.size) :=
    Nat.le_mul_of_pos_right _ (by omega)
  dsimp only
  unfold enumW
  simp [topw, D.size] at hrev ⊢
  omega

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.bs_joinL
#print axioms LonelyCx.BSM.bs_enumL
