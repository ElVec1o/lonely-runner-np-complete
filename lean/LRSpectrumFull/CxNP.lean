/-
# LONELY is in NP, and the pseudo-polynomial decider (complexity layer, Stage 1)

Imports `CxCore` (the function algebra `PT` and the typed layer `PTime`) and `LonelyNP`.

IMPORTANT STATUS NOTE.  `PT` is a *stand-in for polynomial time*; the soundness statement
"every `PT` function is computable in polynomial time on a Turing machine" is NOT formalised (see
`CxCore.lean`).  Everything below is a statement about membership in `PT`.

Contents.
* `InNP`, `PolyRed` (many-one reduction realised in `PT`), `PolyRed.trans`.
* `LInst`, `LONELY`: an instance is a list of speeds `V` and a rational threshold `p/q`; it is a
  yes instance when `V` has distinct positive entries, `q > 0` and `V` is `p/q`-lonely.
* `checkLonely`: the verifier, built from `verify` of `LonelyNP`; `checkLonely_complete` gives a
  witness `(v, s)` of encoding size at most `2 * psize x + 3`; `checkLonely_sound`; `PTime.checkLonely`;
  `lonely_inNP : InNP LONELY`.
* `pseudoDec`: a `PT`-computable decider which receives `max V` in unary; `pseudoDec_spec`,
  `PTime.pseudoDec`.  This is the formal content of "pseudo-polynomial".
-/
import LRSpectrumFull.CxCore
import LRSpectrumFull.LonelyNP

namespace LonelyCx

open LonelyNP

/-! ## 1. Classes -/

section Classes
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

/-- NP for languages of encoded instances: a `PT` Boolean verifier and a polynomial witness bound.
The witness type `ω` carries its own encoding. -/
def InNP (L : Set α) : Prop :=
  ∃ (ω : Type) (_ : Enc ω) (R : α × ω → Bool), PTime R ∧
    ∃ c : ℕ, ∀ a, a ∈ L ↔ ∃ w : ω, psize w ≤ (psize a + c) ^ c ∧ R (a, w) = true

/-- Many-one (Karp) reduction realised in `PT`. -/
def PolyRed (A : Set α) (B : Set β) : Prop := ∃ f : α → β, PTime f ∧ ∀ a, a ∈ A ↔ f a ∈ B

theorem PolyRed.trans {A : Set α} {B : Set β} {C : Set γ} (h1 : PolyRed A B) (h2 : PolyRed B C) :
    PolyRed A C := by
  obtain ⟨f, hf, hfe⟩ := h1
  obtain ⟨g, hg, hge⟩ := h2
  exact ⟨fun a => g (f a), hg.comp' hf, fun a => by rw [hfe, hge]⟩

end Classes

/-! ## 2. The instance language -/

/-- An instance of LONELY: the speeds and the threshold `p/q`. -/
abbrev LInst := List ℕ × ℕ × ℕ

/-- Distinct positive speeds. -/
def WFV (l : List ℕ) : Prop := l.Nodup ∧ ∀ v ∈ l, 0 < v

/-- Well-formedness test, written with a count (no deduplication needed): every entry is positive
and occurs exactly once. -/
def wfVB (l : List ℕ) : Bool :=
  l.all fun x => decide (1 ≤ x) && decide ((l.filter fun y => decide (y = x)).length ≤ 1)

/-- LONELY: `V` has distinct positive entries, `q > 0` and `V` is `p/q`-lonely
(some time keeps every runner at distance at least `p/q` from the integers). -/
def LONELY : Set LInst :=
  {x | WFV x.1 ∧ 0 < x.2.2 ∧ Lonely x.1.toFinset ((x.2.1 : ℝ) / x.2.2)}

theorem filter_len_eq_count (l : List ℕ) (x : ℕ) :
    (l.filter fun y => decide (y = x)).length = l.count x := by
  rw [List.count_eq_length_filter]
  rfl

theorem wfVB_iff (l : List ℕ) : wfVB l = true ↔ WFV l := by
  unfold wfVB WFV
  rw [List.all_eq_true, List.nodup_iff_count_le_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq, filter_len_eq_count]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun v hv => (h v hv).1⟩
    by_cases ha : a ∈ l
    · exact (h a ha).2
    · simp [List.count_eq_zero_of_not_mem ha]
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h2 x hx, h1 x⟩

/-! ## 3. The verifier -/

/-- Boolean form of `verify`. -/
def verifyB (p q v s w : ℕ) : Bool :=
  decide (p * (q * v) ≤ q * (((s * q + p) * w) % (q * v))) &&
    decide (q * (((s * q + p) * w) % (q * v)) ≤ (q - p) * (q * v))

theorem verifyB_iff (p q v s w : ℕ) : verifyB p q v s w = true ↔ verify p q v s w := by
  simp [verifyB, verify]

/-- The verifier.  Input: an instance `(V, p, q)` and a witness `(v, s)`, the left endpoint
`(s + p/q)/v` of Section 2 of the note.  Four cases: `V = []`, `p = 0`, otherwise `2p ≤ q` and the
integer test of `verify` against every speed. -/
def checkLonely (x : LInst × (ℕ × ℕ)) : Bool :=
  wfVB x.1.1 && decide (1 ≤ x.1.2.2) &&
    (decide (x.1.1.length = 0) || decide (x.1.2.1 = 0) ||
      (decide (2 * x.1.2.1 ≤ x.1.2.2) && decide (x.2.1 ∈ x.1.1) && decide (x.2.2 + 1 ≤ x.2.1) &&
        x.1.1.all fun w => verifyB x.1.2.1 x.1.2.2 x.2.1 x.2.2 w))

theorem dist1_le_half (x : ℝ) : dist1 x ≤ 1 / 2 := abs_sub_round x

theorem psize_mem_le {v : ℕ} {V : List ℕ} (h : v ∈ V) : psize v ≤ psize V := by
  unfold psize
  exact D.size_le_of_mem_toList (by rw [toList_enc]; exact List.mem_map_of_mem h)

theorem psize_inst_ge (V : List ℕ) (p q : ℕ) : psize V ≤ psize ((V, p, q) : LInst) := by
  show (enc V).size ≤ (D.p (enc V) (D.p (D.n p) (D.n q))).size
  simp only [D.size]; omega

theorem psize_pair (v s : ℕ) : psize ((v, s) : ℕ × ℕ) = Nat.size v + Nat.size s + 3 := by
  show (D.p (D.n v) (D.n s)).size = _
  simp only [D.size]; omega

theorem lonely_zero (V : Finset ℕ) (q : ℕ) : Lonely V (((0 : ℕ) : ℝ) / q) :=
  ⟨0, fun w _ => by simpa using dist1_nonneg _⟩

/-- Soundness of the verifier (the bound on the witness is not needed). -/
theorem checkLonely_sound (x : LInst) (w : ℕ × ℕ) (h : checkLonely (x, w) = true) : x ∈ LONELY := by
  obtain ⟨V, p, q⟩ := x
  obtain ⟨v, s⟩ := w
  simp only [checkLonely, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hwf, hq⟩, h⟩ := h
  have hwf' := (wfVB_iff V).1 hwf
  refine ⟨hwf', hq, ?_⟩
  rcases h with (h | h) | ⟨⟨⟨h2, hv⟩, hs⟩, hall⟩
  · have : V = [] := List.length_eq_zero_iff.1 h
    subst this
    exact ⟨0, by simp⟩
  · subst h
    exact lonely_zero _ _
  · rcases Nat.eq_zero_or_pos p with h0 | hp
    · subst h0
      exact lonely_zero _ _
    · have hne : V.toFinset.Nonempty := ⟨v, by simpa using hv⟩
      refine (lonely_iff_verify V.toFinset hne (fun u hu => hwf'.2 u (by simpa using hu)) p q hp h2).2
        ⟨v, by simpa using hv, s, by omega, fun u hu => ?_⟩
      exact (verifyB_iff _ _ _ _ _).1 (hall u (by simpa using hu))

/-- Completeness with the explicit witness bound: a witness `(v, s)` of encoding size at most
`2 * psize x + 3` (it is `(0,0)`, of size 3, in the degenerate cases). -/
theorem checkLonely_complete (x : LInst) (hx : x ∈ LONELY) :
    ∃ w : ℕ × ℕ, psize w ≤ 2 * psize x + 3 ∧ checkLonely (x, w) = true := by
  obtain ⟨V, p, q⟩ := x
  obtain ⟨hwf, hq, hlon⟩ := hx
  have hwf' := (wfVB_iff V).2 hwf
  have h0 : psize ((0, 0) : ℕ × ℕ) ≤ 2 * psize ((V, p, q) : LInst) + 3 := by
    rw [psize_pair]; simp [Nat.size]
  have hw : wfVB V = true := hwf'
  have hq1 : 1 ≤ q := hq
  rcases Nat.eq_zero_or_pos V.length with hl | hl
  · refine ⟨(0, 0), h0, ?_⟩
    simp [checkLonely, hw, hq1, hl]
  · have hne : V.toFinset.Nonempty := by
      rw [List.toFinset_nonempty_iff]
      intro h; subst h; simp at hl
    by_cases hp0 : p = 0
    · refine ⟨(0, 0), h0, ?_⟩
      simp [checkLonely, hw, hq1, hp0]
    · have hp : 0 < p := Nat.pos_of_ne_zero hp0
      have h2 : 2 * p ≤ q := by
        obtain ⟨t, ht⟩ := hlon
        obtain ⟨v, hv⟩ := hne
        have h1 := (ht v hv).trans (dist1_le_half _)
        have hqr : (0 : ℝ) < q := by exact_mod_cast hq
        rw [div_le_iff₀ hqr] at h1
        have : (2 * p : ℝ) ≤ q := by linarith
        exact_mod_cast this
      obtain ⟨v, hv, s, hs, hall⟩ :=
        (lonely_iff_verify V.toFinset hne (fun u hu => hwf.2 u (by simpa using hu)) p q hp h2).1 hlon
      have hvl : v ∈ V := by simpa using hv
      have hall' : V.all (fun w => verifyB p q v s w) = true :=
        List.all_eq_true.2 fun u hu => (verifyB_iff _ _ _ _ _).2 (hall u (by simpa using hu))
      have hs' : s + 1 ≤ v := hs
      refine ⟨(v, s), ?_, ?_⟩
      · rw [psize_pair]
        have h1 := psize_mem_le hvl
        have h2' := psize_inst_ge V p q
        have h3 : psize v = Nat.size v + 1 := rfl
        have h4 := Nat.size_le_size hs.le
        omega
      · simp [checkLonely, hw, hq1, h2, hvl, hs', hall']

/-! ## 4. `PT` realisation of the verifier -/

section PTimeLemmas
variable {α : Type} [Enc α]

theorem PTime.verifyB' {fp fq fv fs fw : α → ℕ} (hp : PTime fp) (hq : PTime fq) (hv : PTime fv)
    (hs : PTime fs) (hw : PTime fw) :
    PTime fun a => verifyB (fp a) (fq a) (fv a) (fs a) (fw a) := by
  have hqv := hq.mul' hv
  have hr := (((hs.mul' hq).add' hp).mul' hw).mod' hqv
  exact ((hp.mul' hqv).ble' (hq.mul' hr)).and' ((hq.mul' hr).ble' ((hq.sub' hp).mul' hqv))

/-- Generic closure forms of the list primitives, with the list given as a function of the input. -/
theorem PTime.any' {β : Type} [Enc β] {c : α × β → Bool} {l : α → List β}
    (hc : PTime c) (hl : PTime l) : PTime fun a => (l a).any fun b => c (a, b) :=
  (PTime.list_any hc).comp' (PTime.id'.pair' hl)

theorem PTime.all' {β : Type} [Enc β] {c : α × β → Bool} {l : α → List β}
    (hc : PTime c) (hl : PTime l) : PTime fun a => (l a).all fun b => c (a, b) :=
  (PTime.list_all hc).comp' (PTime.id'.pair' hl)

theorem PTime.length' {β : Type} [Enc β] {l : α → List β} (hl : PTime l) :
    PTime fun a => (l a).length :=
  PTime.list_length.comp' hl

theorem PTime.elem' {v : α → ℕ} {l : α → List ℕ} (hv : PTime v) (hl : PTime l) :
    PTime fun a => decide (v a ∈ l a) :=
  PTime.list_elem.comp' (hv.pair' hl)

theorem PTime.wfVB : PTime wfVB := by
  have hcnt : PTime fun z : ℕ × List ℕ => (z.2.filter fun y => decide (y = z.1)).length :=
    PTime.list_count (c := fun y : ℕ × ℕ => decide (y.2 = y.1)) (PTime.beq' PTime.snd' PTime.fst')
  have hc : PTime fun y : List ℕ × ℕ =>
      decide (1 ≤ y.2) && decide ((y.1.filter fun z => decide (z = y.2)).length ≤ 1) :=
    ((PTime.const' 1).ble' PTime.snd').and'
      ((hcnt.comp' (PTime.snd'.pair' PTime.fst')).ble' (PTime.const' 1))
  exact (PTime.all' hc PTime.id')

theorem PTime.checkLonely : PTime checkLonely := by
  have hV : PTime fun x : LInst × (ℕ × ℕ) => x.1.1 := PTime.fst'.comp' PTime.fst'
  have hp : PTime fun x : LInst × (ℕ × ℕ) => x.1.2.1 := PTime.fst'.comp' (PTime.snd'.comp' PTime.fst')
  have hq : PTime fun x : LInst × (ℕ × ℕ) => x.1.2.2 := PTime.snd'.comp' (PTime.snd'.comp' PTime.fst')
  have hv : PTime fun x : LInst × (ℕ × ℕ) => x.2.1 := PTime.fst'.comp' PTime.snd'
  have hs : PTime fun x : LInst × (ℕ × ℕ) => x.2.2 := PTime.snd'.comp' PTime.snd'
  have hall : PTime fun x : LInst × (ℕ × ℕ) =>
      x.1.1.all fun w => verifyB x.1.2.1 x.1.2.2 x.2.1 x.2.2 w :=
    PTime.all' (c := fun y : (LInst × (ℕ × ℕ)) × ℕ =>
        verifyB y.1.1.2.1 y.1.1.2.2 y.1.2.1 y.1.2.2 y.2)
      (PTime.verifyB' (hp.comp' PTime.fst') (hq.comp' PTime.fst') (hv.comp' PTime.fst')
        (hs.comp' PTime.fst') PTime.snd') hV
  have hcase : PTime fun x : LInst × (ℕ × ℕ) =>
      (decide (2 * x.1.2.1 ≤ x.1.2.2) && decide (x.2.1 ∈ x.1.1) && decide (x.2.2 + 1 ≤ x.2.1) &&
        x.1.1.all fun w => verifyB x.1.2.1 x.1.2.2 x.2.1 x.2.2 w) :=
    ((((PTime.const' 2).mul' hp).ble' hq).and' (hv.elem' hV)).and'
      ((hs.add' (PTime.const' 1)).ble' hv) |>.and' hall
  have hlen : PTime fun x : LInst × (ℕ × ℕ) => decide (x.1.1.length = 0) :=
    (hV.length').beq' (PTime.const' 0)
  exact ((PTime.wfVB.comp' hV).and' ((PTime.const' 1).ble' hq)).and'
    ((hlen.or' (hp.beq' (PTime.const' 0))).or' hcase)

/-- **Stage 1.  LONELY is in NP**, relative to the function algebra `PT`: a `PT` verifier and
witnesses of encoding size at most `2 * psize x + 3`. -/
theorem lonely_inNP : InNP LONELY := by
  refine ⟨ℕ × ℕ, inferInstance, checkLonely, PTime.checkLonely, 3, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, hc⟩ := checkLonely_complete x hx
    refine ⟨w, hw.trans ?_, hc⟩
    have : (psize x + 3) ^ 3 = psize x ^ 3 + 9 * psize x ^ 2 + 27 * psize x + 27 := by ring
    omega
  · rintro ⟨w, _, hc⟩
    exact checkLonely_sound x w hc

/-! ## 5. The pseudo-polynomial decider (`max V` in unary) -/

/-- Maximal speed (`0` for the empty list). -/
def maxV (l : List ℕ) : ℕ := l.foldr max 0

theorem le_maxV {v : ℕ} {l : List ℕ} (h : v ∈ l) : v ≤ maxV l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [maxV, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The decider.  Input: an instance and a unary string `u : List Unit`; the speed `v` and the
residue `s` are searched in `V` and in `[0, length u)`.  When `max V ≤ length u` this decides
LONELY (`pseudoDec_spec`), and it is a `PT` function of the pair (`PTime.pseudoDec`): running time
polynomial in the number of speeds, the bit length of the speeds and of `p, q`, and `max V` itself.
This is the formal content of "pseudo-polynomial": polynomial when `max V` is measured in unary. -/
def pseudoDec (y : LInst × List Unit) : Bool :=
  wfVB y.1.1 && decide (1 ≤ y.1.2.2) &&
    (decide (y.1.1.length = 0) || decide (y.1.2.1 = 0) ||
      (decide (2 * y.1.2.1 ≤ y.1.2.2) &&
        y.1.1.any fun v => (List.range y.2.length).any fun s =>
          decide (s + 1 ≤ v) && y.1.1.all fun w => verifyB y.1.2.1 y.1.2.2 v s w))

theorem pseudoDec_iff (y : LInst × List Unit) (hy : maxV y.1.1 ≤ y.2.length) :
    pseudoDec y = true ↔ ∃ w : ℕ × ℕ, checkLonely (y.1, w) = true := by
  obtain ⟨⟨V, p, q⟩, u⟩ := y
  simp only [pseudoDec, checkLonely, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true, List.mem_range] at hy ⊢
  constructor
  · rintro ⟨hwq, (h | h) | ⟨h2, v, hv, s, hs, hsv, hall⟩⟩
    · exact ⟨(0, 0), hwq, Or.inl (Or.inl h)⟩
    · exact ⟨(0, 0), hwq, Or.inl (Or.inr h)⟩
    · exact ⟨(v, s), hwq, Or.inr ⟨⟨⟨h2, hv⟩, hsv⟩, hall⟩⟩
  · rintro ⟨⟨v, s⟩, hwq, (h | h) | ⟨⟨⟨h2, hv⟩, hsv⟩, hall⟩⟩
    · exact ⟨hwq, Or.inl (Or.inl h)⟩
    · exact ⟨hwq, Or.inl (Or.inr h)⟩
    · refine ⟨hwq, Or.inr ⟨h2, v, hv, s, ?_, hsv, hall⟩⟩
      have := le_maxV hv
      simp only at hsv
      omega

/-- Correctness of the pseudo-polynomial decider: whenever the unary string is at least as long as
`max V`, it decides LONELY. -/
theorem pseudoDec_spec (y : LInst × List Unit) (hy : maxV y.1.1 ≤ y.2.length) :
    pseudoDec y = true ↔ y.1 ∈ LONELY := by
  rw [pseudoDec_iff y hy]
  constructor
  · rintro ⟨w, hw⟩
    exact checkLonely_sound _ w hw
  · intro hx
    obtain ⟨w, _, hw⟩ := checkLonely_complete _ hx
    exact ⟨w, hw⟩

theorem PTime.pseudoDec_core {α : Type} [Enc α] {fV : α → List ℕ} {fp fq fv : α → ℕ}
    {fn : α → List Unit} (hV : PTime fV) (hp : PTime fp) (hq : PTime fq) (hv : PTime fv)
    (hn : PTime fn) :
    PTime fun a => (List.range (fn a).length).any fun s =>
      decide (s + 1 ≤ fv a) && (fV a).all fun w => verifyB (fp a) (fq a) (fv a) s w := by
  have hc : PTime fun t : α × ℕ =>
      decide (t.2 + 1 ≤ fv t.1) && (fV t.1).all fun w => verifyB (fp t.1) (fq t.1) (fv t.1) t.2 w :=
    ((PTime.snd'.add' (PTime.const' 1)).ble' (hv.comp' PTime.fst')).and'
      (PTime.all' (c := fun r : (α × ℕ) × ℕ =>
          verifyB (fp r.1.1) (fq r.1.1) (fv r.1.1) r.1.2 r.2)
        (PTime.verifyB' (hp.comp' (PTime.fst'.comp' PTime.fst')) (hq.comp' (PTime.fst'.comp' PTime.fst'))
          (hv.comp' (PTime.fst'.comp' PTime.fst')) (PTime.snd'.comp' PTime.fst') PTime.snd')
        (hV.comp' PTime.fst'))
  exact PTime.any' hc (PTime.list_range_length.comp' hn)

theorem PTime.pseudoDec : PTime pseudoDec := by
  have hV : PTime fun y : LInst × List Unit => y.1.1 := PTime.fst'.comp' PTime.fst'
  have hp : PTime fun y : LInst × List Unit => y.1.2.1 := PTime.fst'.comp' (PTime.snd'.comp' PTime.fst')
  have hq : PTime fun y : LInst × List Unit => y.1.2.2 := PTime.snd'.comp' (PTime.snd'.comp' PTime.fst')
  have hn : PTime fun y : LInst × List Unit => y.2 := PTime.snd'
  have hex : PTime fun y : LInst × List Unit =>
      y.1.1.any fun v => (List.range y.2.length).any fun s =>
        decide (s + 1 ≤ v) && y.1.1.all fun w => verifyB y.1.2.1 y.1.2.2 v s w :=
    PTime.any' (c := fun t : (LInst × List Unit) × ℕ =>
        (List.range t.1.2.length).any fun s =>
          decide (s + 1 ≤ t.2) && t.1.1.1.all fun w => verifyB t.1.1.2.1 t.1.1.2.2 t.2 s w)
      (PTime.pseudoDec_core (hV.comp' PTime.fst') (hp.comp' PTime.fst') (hq.comp' PTime.fst')
        PTime.snd' (hn.comp' PTime.fst')) hV
  have hlen : PTime fun y : LInst × List Unit => decide (y.1.1.length = 0) :=
    (hV.length').beq' (PTime.const' 0)
  exact ((PTime.wfVB.comp' hV).and' ((PTime.const' 1).ble' hq)).and'
    ((hlen.or' (hp.beq' (PTime.const' 0))).or' ((((PTime.const' 2).mul' hp).ble' hq).and' hex))

end PTimeLemmas

/-! ## 6. Sanity checks (`#eval`) against known values of the loneliness spectrum

`ML(V)` is the largest `δ` with `V` `δ`-lonely.  `lonelyAt V p q` runs the `PT`-computable decider
with the unary string of length `max V`.  Known values: `ML{1} = 1/2`, `ML{1,2} = 1/3`,
`ML{1,2,3} = 1/4`, `ML{1,2,3,4} = 1/5`, `ML{1,3,4,7} = 1/5` (tight for the conjectured bound
`1/(n+1)`); so each set is lonely at `ML` and not lonely at the next fraction above it. -/

def lonelyAt (V : List ℕ) (p q : ℕ) : Bool :=
  pseudoDec ((V, p, q), List.replicate (maxV V) ())

/-- A witness found by exhaustive search over `(v, s)`, `s < v`, and checked by the verifier. -/
def findWitness (V : List ℕ) (p q : ℕ) : Option (ℕ × ℕ) :=
  (V.flatMap fun v => (List.range v).map fun s => (v, s)).find? fun w => checkLonely ((V, p, q), w)

-- ML{1} = 1/2
#eval (lonelyAt [1] 1 2, lonelyAt [1] 51 100)                -- (true, false)
-- ML{1,2} = 1/3
#eval (lonelyAt [1, 2] 1 3, lonelyAt [1, 2] 2 5)             -- (true, false)
-- ML{1,2,3} = 1/4
#eval (lonelyAt [1, 2, 3] 1 4, lonelyAt [1, 2, 3] 2 7)       -- (true, false)
-- ML{1,2,3,4} = 1/5
#eval (lonelyAt [1, 2, 3, 4] 1 5, lonelyAt [1, 2, 3, 4] 3 14)  -- (true, false)
-- ML{1,3,4,7} = 1/5, tight
#eval (lonelyAt [1, 3, 4, 7] 1 5, lonelyAt [1, 3, 4, 7] 2 9)   -- (true, false)
-- witnesses for the yes instances, and none for the no instances
#eval [findWitness [1, 2, 3] 1 4, findWitness [1, 2, 3] 2 7,
       findWitness [1, 3, 4, 7] 1 5, findWitness [1, 3, 4, 7] 2 9]
-- ill-formed instances are rejected: repeated speed, zero speed, q = 0
#eval (lonelyAt [1, 1, 2] 1 4, lonelyAt [0, 1] 1 4, lonelyAt [1, 2] 1 0)   -- (false, false, false)
-- thresholds p/12 for V = {1,2,3,4} (ML = 1/5): lonely exactly for p = 0, 1, 2 (2/12 < 1/5 < 3/12)
#eval (List.range 13).map fun p => (lonelyAt [1, 2, 3, 4] p 12).toNat

/-! ## 7. NP is closed under many-one reductions -/

section Closure
variable {α β : Type} [Enc α] [Enc β]

theorem PTime.psize' {γ : Type} [Enc γ] : PTime (fun w : γ => psize w) :=
  ⟨_, PT.sz, fun _ => rfl⟩

theorem PTime.pow_nat (e : ℕ) : PTime (fun s : ℕ => s ^ e) := by
  induction e with
  | zero => exact (PTime.const' 1).of_eq fun s => by simp
  | succ e ih => exact (ih.mul' PTime.id').of_eq fun s => by simp [pow_succ]

theorem InNP.of_red {A : Set α} {B : Set β} (h : PolyRed A B) (hB : InNP B) : InNP A := by
  obtain ⟨f, hf, hfe⟩ := h
  obtain ⟨ω, inst, R, hR, c, hc⟩ := hB
  obtain ⟨c', hc'⟩ : PolyBdd psize (fun a => (psize (f a) + c) ^ c) :=
    PolyBdd.comp (sz' := fun s : ℕ => s) (F := fun s => (s + c) ^ c) (G := fun a => psize (f a))
      ⟨c, fun s => le_rfl⟩ hf.psize_le
  refine ⟨ω, inst, fun x => R (f x.1, x.2) && decide (psize x.2 ≤ (psize (f x.1) + c) ^ c), ?_,
    c', fun a => ?_⟩
  · have hfa : PTime fun x : α × ω => f x.1 := hf.comp' PTime.fst'
    have hps : PTime fun x : α × ω => psize (f x.1) := PTime.psize'.comp' hfa
    have hb : PTime fun x : α × ω => (psize (f x.1) + c) ^ c :=
      (PTime.pow_nat c).comp' (hps.add' (PTime.const' c))
    exact (hR.comp' (hfa.pair' PTime.snd')).and' ((PTime.psize'.comp' PTime.snd').ble' hb)
  · rw [hfe, hc]
    constructor
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, hw.trans (hc' a), by simp [hRw, hw]⟩
    · rintro ⟨w, _, hw⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨w, hw.2, hw.1⟩

end Closure

end LonelyCx

#print axioms LonelyCx.PolyRed.trans
#print axioms LonelyCx.InNP.of_red
#print axioms LonelyCx.checkLonely_sound
#print axioms LonelyCx.checkLonely_complete
#print axioms LonelyCx.PTime.checkLonely
#print axioms LonelyCx.lonely_inNP
#print axioms LonelyCx.pseudoDec_spec
#print axioms LonelyCx.PTime.pseudoDec
