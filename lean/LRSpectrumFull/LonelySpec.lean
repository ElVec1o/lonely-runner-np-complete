import Mathlib.Tactic
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPWindow

/-!
# Two elementary spectrum statements about lonely-runner values

Everything here is elementary; no torus or linear-programming machinery is used.

**Part 1 (repeated or negated speeds).**  For a finite multiset `m` of integer speeds,
`LonelyM m δ` says that some time `t` keeps every speed at distance `≥ δ` from the integers, and
`IsMLM m M` says that `M` is the largest such `δ`.  We prove that adding a speed `a` to `m` when
`a` or `-a` is already present changes `LonelyM` for no `δ`; more generally two multisets that
cover each other up to sign have the same `LonelyM` and the same `IsMLM`.  The multiset notions
agree with `LonelyNP.Lonely` / `LonelyNPWindow.IsML` of the finset of absolute values.  In
particular, for `n ≥ 2`, any multiset made of `1, …, n-1` together with further nonzero speeds of
absolute value at most `n-1` has the same maximal loneliness as `{1, …, n-1}`.

**Part 2 (merging two columns, `j = 2`).**  Let `A` be a family of `n` nonzero rows in `ℤ²` of
rank `2`.  `Lonely2 A δ` says that some point of the 2-torus keeps every `A i · u` at distance
`≥ δ` from `ℤ`.  We prove that there is a coprime `w ∈ ℤ²` with every `A i · w ≠ 0` and two
different rows `i ≠ j` with `|A i · w| = |A j · w|`, so the one-parameter speeds `A w` take at most
`n - 1` distinct absolute values, and every `δ` for which these speeds are lonely is a `δ` for
which `A` is lonely (hence `ML_1(A w) ≤ ML_2(A)`).

The statement "ML_2(A) is the maximum over such directions of ML_1(A w)" is NOT claimed: it is
false in general (computed counterexamples with entries `≤ 4`), and is not formalised.
-/

open Finset LonelyNP

namespace LonelySpec

/-! ### Part 1: multisets of integer speeds -/

/-- The multiset `m` of integer speeds is `δ`-lonely. -/
def LonelyM (m : Multiset ℤ) (δ : ℝ) : Prop := ∃ t : ℝ, ∀ s ∈ m, δ ≤ dist1 (t * (s : ℝ))

/-- `M` is the maximal loneliness of the multiset `m`. -/
def IsMLM (m : Multiset ℤ) (M : ℝ) : Prop := LonelyM m M ∧ ∀ δ : ℝ, M < δ → ¬ LonelyM m δ

lemma dist1_mul_neg (t x : ℝ) : dist1 (t * (-x)) = dist1 (t * x) := by
  rw [mul_neg, dist1_neg]

/-- If every element of `m'` is, up to sign, an element of `m`, loneliness of `m` gives that of `m'`. -/
lemma lonelyM_of_covered {m m' : Multiset ℤ} (h : ∀ s ∈ m', s ∈ m ∨ -s ∈ m) {δ : ℝ}
    (hm : LonelyM m δ) : LonelyM m' δ := by
  obtain ⟨t, ht⟩ := hm
  refine ⟨t, fun s hs => ?_⟩
  rcases h s hs with h1 | h1
  · exact ht s h1
  · have := ht (-s) h1
    push_cast at this
    rwa [dist1_mul_neg] at this

/-- Two multisets covering each other up to sign are `δ`-lonely for the same `δ`. -/
theorem lonelyM_congr {m m' : Multiset ℤ} (h : ∀ s ∈ m', s ∈ m ∨ -s ∈ m)
    (h' : ∀ s ∈ m, s ∈ m' ∨ -s ∈ m') (δ : ℝ) : LonelyM m δ ↔ LonelyM m' δ :=
  ⟨lonelyM_of_covered h, lonelyM_of_covered h'⟩

/-- Same maximal loneliness for multisets covering each other up to sign. -/
theorem isMLM_congr {m m' : Multiset ℤ} (h : ∀ s ∈ m', s ∈ m ∨ -s ∈ m)
    (h' : ∀ s ∈ m, s ∈ m' ∨ -s ∈ m') (M : ℝ) : IsMLM m M ↔ IsMLM m' M := by
  unfold IsMLM
  rw [lonelyM_congr h h' M]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun δ hδ => by rw [← lonelyM_congr h h' δ]; exact h2 δ hδ⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun δ hδ => by rw [lonelyM_congr h h' δ]; exact h2 δ hδ⟩

/-- A repeated speed `a` (or the negative `-a` of a present speed) changes nothing. -/
theorem lonelyM_cons_of_mem {a : ℤ} {m : Multiset ℤ} (h : a ∈ m ∨ -a ∈ m) (δ : ℝ) :
    LonelyM (a ::ₘ m) δ ↔ LonelyM m δ := by
  apply lonelyM_congr
  · intro s hs; exact Or.inl (Multiset.mem_cons_of_mem hs)
  · intro s hs
    rcases Multiset.mem_cons.1 hs with rfl | hs
    · exact h
    · exact Or.inl hs

theorem isMLM_cons_of_mem {a : ℤ} {m : Multiset ℤ} (h : a ∈ m ∨ -a ∈ m) (M : ℝ) :
    IsMLM (a ::ₘ m) M ↔ IsMLM m M := by
  apply isMLM_congr
  · intro s hs; exact Or.inl (Multiset.mem_cons_of_mem hs)
  · intro s hs
    rcases Multiset.mem_cons.1 hs with rfl | hs
    · exact h
    · exact Or.inl hs

/-- Negating one speed changes nothing. -/
theorem isMLM_cons_neg (a : ℤ) (m : Multiset ℤ) (M : ℝ) :
    IsMLM ((-a) ::ₘ m) M ↔ IsMLM (a ::ₘ m) M := by
  apply isMLM_congr
  · intro s hs
    rcases Multiset.mem_cons.1 hs with rfl | hs
    · right; simp
    · exact Or.inl (Multiset.mem_cons_of_mem hs)
  · intro s hs
    rcases Multiset.mem_cons.1 hs with rfl | hs
    · right; simp
    · exact Or.inl (Multiset.mem_cons_of_mem hs)

/-- Bridge to the finset notion of `LonelyNP`: the finset of absolute values of the speeds. -/
def absSet (m : Multiset ℤ) : Finset ℕ := m.toFinset.image Int.natAbs

lemma dist1_mul_natAbs (t : ℝ) (s : ℤ) : dist1 (t * (s : ℝ)) = dist1 (t * (s.natAbs : ℝ)) := by
  have hc : ((s.natAbs : ℕ) : ℝ) = |(s : ℝ)| := by simp
  rw [hc]
  rcases abs_cases (s : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, dist1_mul_neg]

theorem lonelyM_iff_lonely (m : Multiset ℤ) (δ : ℝ) : LonelyM m δ ↔ Lonely (absSet m) δ := by
  unfold LonelyM Lonely absSet
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun v hv => ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
    rw [← dist1_mul_natAbs]
    exact ht s (Multiset.mem_toFinset.1 hs)
  · rintro ⟨t, ht⟩
    refine ⟨t, fun s hs => ?_⟩
    rw [dist1_mul_natAbs]
    exact ht _ (Finset.mem_image.2 ⟨s, Multiset.mem_toFinset.2 hs, rfl⟩)

theorem isMLM_iff_isML (m : Multiset ℤ) (M : ℝ) : IsMLM m M ↔ IsML (absSet m) M := by
  unfold IsMLM IsML
  simp only [lonelyM_iff_lonely]

/-- The Kravitz-shaped consequence: the ladder `{1, …, n-1}` together with any further speeds of
absolute value between `1` and `n-1` has the same maximal loneliness as `{1, …, n-1}`. -/
theorem isMLM_ladder_extra (n : ℕ) (e : Multiset ℤ) (he : ∀ x ∈ e, 1 ≤ |x| ∧ |x| ≤ (n : ℤ) - 1)
    (M : ℝ) : IsMLM ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).val + e) M ↔
      IsMLM (Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).val M := by
  apply isMLM_congr
  · intro s hs; exact Or.inl (Multiset.mem_add.2 (Or.inl hs))
  · intro s hs
    rcases Multiset.mem_add.1 hs with h | h
    · exact Or.inl h
    · obtain ⟨h1, h2⟩ := he s h
      rcases le_total 0 s with hs0 | hs0
      · left; rw [abs_of_nonneg hs0] at h1 h2
        exact Finset.mem_Icc.2 ⟨h1, h2⟩
      · right; rw [abs_of_nonpos hs0] at h1 h2
        exact Finset.mem_Icc.2 ⟨h1, h2⟩

/-- Concretely for finsets: `IsML` of the ladder together with extra speeds `≤ n-1`. -/
theorem isML_ladder_extra (n : ℕ) (E : Finset ℕ) (hE : ∀ x ∈ E, 1 ≤ x ∧ x ≤ n - 1) (M : ℝ) :
    IsML (Finset.Icc 1 (n - 1) ∪ E) M ↔ IsML (Finset.Icc 1 (n - 1)) M := by
  have : Finset.Icc 1 (n - 1) ∪ E = Finset.Icc 1 (n - 1) := by
    apply Finset.union_eq_left.2
    intro x hx; exact Finset.mem_Icc.2 (hE x hx)
  rw [this]

/-! ### Part 2: merging two columns -/

/-- A family of `n` rows in `ℤ²` is `δ`-lonely on the 2-torus. -/
def Lonely2 {n : ℕ} (A : Fin n → ℤ × ℤ) (δ : ℝ) : Prop :=
  ∃ x y : ℝ, ∀ i, δ ≤ dist1 (((A i).1 : ℝ) * x + ((A i).2 : ℝ) * y)

def IsML2 {n : ℕ} (A : Fin n → ℤ × ℤ) (M : ℝ) : Prop :=
  Lonely2 A M ∧ ∀ δ : ℝ, M < δ → ¬ Lonely2 A δ

/-- The speed of row `i` along the direction `w`. -/
def spd {n : ℕ} (A : Fin n → ℤ × ℤ) (w : ℤ × ℤ) (i : Fin n) : ℤ :=
  (A i).1 * w.1 + (A i).2 * w.2

/-- The `2 × 2` determinant of two integer vectors. -/
def det2 (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

/-- Loneliness of the speeds `A w` along a line gives loneliness of `A` on the torus. -/
theorem lonely2_of_lonelyM {n : ℕ} (A : Fin n → ℤ × ℤ) (w : ℤ × ℤ) {δ : ℝ}
    (h : LonelyM (Finset.univ.val.map (spd A w)) δ) : Lonely2 A δ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t * w.1, t * w.2, fun i => ?_⟩
  have := ht (spd A w i) (Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)
  have e : ((A i).1 : ℝ) * (t * w.1) + ((A i).2 : ℝ) * (t * w.2) = t * ((spd A w i : ℤ) : ℝ) := by
    unfold spd; push_cast; ring
  rw [e]; exact this

/-- `ML_1(A w) ≤ ML_2(A)`. -/
theorem ml_line_le {n : ℕ} (A : Fin n → ℤ × ℤ) (w : ℤ × ℤ) {M1 M2 : ℝ}
    (h1 : IsMLM (Finset.univ.val.map (spd A w)) M1) (h2 : IsML2 A M2) : M1 ≤ M2 := by
  by_contra hlt
  push Not at hlt
  exact h2.2 M1 hlt (lonely2_of_lonelyM A w h1.1)

/-! #### Choosing the direction -/

lemma exists_shear {n : ℕ} (A : Fin n → ℤ × ℤ) (hnz : ∀ i, A i ≠ 0) :
    ∃ t : ℤ, ∀ i, (A i).2 - t * (A i).1 ≠ 0 := by
  refine ⟨1 + ∑ i, |(A i).2|, fun i h => ?_⟩
  set t : ℤ := 1 + ∑ i, |(A i).2| with ht
  have hsum : 0 ≤ ∑ i, |(A i).2| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hle : |(A i).2| ≤ ∑ i, |(A i).2| :=
    Finset.single_le_sum (f := fun i => |(A i).2|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  by_cases ha : (A i).1 = 0
  · apply hnz i
    refine Prod.ext ha ?_
    simp only [ha, mul_zero, sub_zero] at h
    simpa using h
  · have hb : (A i).2 = t * (A i).1 := by linarith
    have h1 : 1 ≤ |(A i).1| := Int.one_le_abs ha
    have h2 : |(A i).2| = t * |(A i).1| := by
      rw [hb, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]
    nlinarith

/-- The key lemma: pairs of vectors in the open half plane `D > 0`, compared by slope. -/
lemma key_le_iff (t : ℤ) (p q : ℤ × ℤ) (hp : 0 < p.2 - t * p.1) (hq : 0 < q.2 - t * q.1) :
    (((p.1 + t * p.2 : ℤ) : ℚ) / ((p.2 - t * p.1 : ℤ) : ℚ)) ≤
        (((q.1 + t * q.2 : ℤ) : ℚ) / ((q.2 - t * q.1 : ℤ) : ℚ)) ↔ det2 p q ≤ 0 := by
  have hpQ : (0 : ℚ) < ((p.2 - t * p.1 : ℤ) : ℚ) := by exact_mod_cast hp
  have hqQ : (0 : ℚ) < ((q.2 - t * q.1 : ℤ) : ℚ) := by exact_mod_cast hq
  rw [div_le_div_iff₀ hpQ hqQ]
  have e : (p.1 + t * p.2) * (q.2 - t * q.1) - (q.1 + t * q.2) * (p.2 - t * p.1)
      = (1 + t ^ 2) * det2 p q := by unfold det2; ring
  have hpos : 0 < 1 + t ^ 2 := by positivity
  constructor
  · intro h
    have h' : (p.1 + t * p.2) * (q.2 - t * q.1) ≤ (q.1 + t * q.2) * (p.2 - t * p.1) := by
      exact_mod_cast h
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hpos hc]
  · intro h
    have : (p.1 + t * p.2) * (q.2 - t * q.1) ≤ (q.1 + t * q.2) * (p.2 - t * p.1) := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le h]
    exact_mod_cast this

/-- Existence of a good direction. -/
theorem exists_merge_dir {n : ℕ} (A : Fin n → ℤ × ℤ) (hnz : ∀ i, A i ≠ 0)
    (hrk : ∃ i j, det2 (A i) (A j) ≠ 0) :
    ∃ w : ℤ × ℤ, IsCoprime w.1 w.2 ∧ (∀ i, spd A w i ≠ 0) ∧
      ∃ i j, i ≠ j ∧ (spd A w i).natAbs = (spd A w j).natAbs := by
  obtain ⟨t, ht⟩ := exists_shear A hnz
  -- oriented rows
  set c : Fin n → ℤ × ℤ := fun i => if 0 < (A i).2 - t * (A i).1 then A i else -(A i) with hc
  have hcor : ∀ i, c i = A i ∨ c i = -(A i) := by
    intro i; simp only [hc]; split_ifs <;> simp
  have hcpos : ∀ i, 0 < (c i).2 - t * (c i).1 := by
    intro i; simp only [hc]
    split_ifs with h
    · exact h
    · have := ht i
      simp only [Prod.snd_neg, Prod.fst_neg]
      push Not at h
      have h' : (A i).2 - t * (A i).1 < 0 := lt_of_le_of_ne h this
      linarith
  have hdet : ∀ i j, det2 (c i) (c j) = 0 ↔ det2 (A i) (A j) = 0 := by
    intro i j
    rcases hcor i with h1 | h1 <;> rcases hcor j with h2 | h2 <;>
      simp only [h1, h2, det2, Prod.fst_neg, Prod.snd_neg] <;> constructor <;> intro h <;> linarith
  have hcne : ∀ i, c i ≠ 0 := by
    intro i h
    have := hcpos i
    rw [h] at this; simp at this
  obtain ⟨i₀, j₀, hij⟩ := hrk
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let key : Fin n → ℚ := fun i =>
    (((c i).1 + t * (c i).2 : ℤ) : ℚ) / (((c i).2 - t * (c i).1 : ℤ) : ℚ)
  obtain ⟨ia, -, hia⟩ := Finset.exists_min_image Finset.univ key hne
  obtain ⟨ib, -, hib⟩ := Finset.exists_max_image Finset.univ key hne
  have hA : ∀ k, det2 (c ia) (c k) ≤ 0 := fun k =>
    (key_le_iff t _ _ (hcpos ia) (hcpos k)).1 (hia k (Finset.mem_univ k))
  have hB : ∀ k, det2 (c k) (c ib) ≤ 0 := fun k =>
    (key_le_iff t _ _ (hcpos k) (hcpos ib)).1 (hib k (Finset.mem_univ k))
  -- the extremal pair is non-parallel
  have hab : det2 (c ia) (c ib) ≠ 0 := by
    intro h0
    have h1 : key ib ≤ key ia :=
      (key_le_iff t _ _ (hcpos ib) (hcpos ia)).2 (by unfold det2 at h0 ⊢; linarith)
    have hall : ∀ k, key k = key ia := fun k =>
      le_antisymm ((hib k (Finset.mem_univ k)).trans h1) (hia k (Finset.mem_univ k))
    have e1 := hall i₀
    have e2 := hall j₀
    have h3 : key i₀ ≤ key j₀ := by rw [e1, e2]
    have h4 : key j₀ ≤ key i₀ := by rw [e1, e2]
    have d1 := (key_le_iff t _ _ (hcpos i₀) (hcpos j₀)).1 h3
    have d2 := (key_le_iff t _ _ (hcpos j₀) (hcpos i₀)).1 h4
    have : det2 (c i₀) (c j₀) = 0 := by unfold det2 at d1 d2 ⊢; linarith
    exact hij ((hdet i₀ j₀).1 this)
  -- the difference vector
  set d : ℤ × ℤ := c ia - c ib with hd
  have hdet_d : ∀ k, 0 ≤ det2 (c k) d := by
    intro k
    have h1 := hA k
    have h2 := hB k
    unfold det2 at h1 h2 ⊢
    simp only [hd, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  have hdet_d_ne : ∀ k, det2 (c k) d ≠ 0 := by
    intro k h
    -- then c k is parallel to both c ia and c ib
    have h1 := hA k
    have h2 := hB k
    unfold det2 at h1 h2 h
    simp only [hd, Prod.fst_sub, Prod.snd_sub] at h
    have e1 : (c ia).1 * (c k).2 - (c ia).2 * (c k).1 = 0 := by nlinarith
    have e2 : (c k).1 * (c ib).2 - (c k).2 * (c ib).1 = 0 := by nlinarith
    apply hab
    have hk := hcne k
    -- (c k) ≠ 0, c ia ∥ c k ∥ c ib
    unfold det2
    by_cases hk1 : (c k).1 = 0
    · have hk2 : (c k).2 ≠ 0 := fun h' => hk (Prod.ext hk1 h')
      rw [hk1] at e1 e2
      have a1 : (c ia).1 = 0 := by
        have : (c ia).1 * (c k).2 = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact h'
        · exact absurd h' hk2
      have b1 : (c ib).1 = 0 := by
        have : (c k).2 * (c ib).1 = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' hk2
        · exact h'
      rw [a1, b1]; ring
    · have : (c k).1 * ((c ia).1 * (c ib).2 - (c ia).2 * (c ib).1) = 0 := by
        have x1 : (c ia).1 * (c k).2 = (c ia).2 * (c k).1 := by linarith
        have x2 : (c k).1 * (c ib).2 = (c k).2 * (c ib).1 := by linarith
        calc (c k).1 * ((c ia).1 * (c ib).2 - (c ia).2 * (c ib).1)
            = (c ia).1 * ((c k).1 * (c ib).2) - (c ia).2 * (c k).1 * (c ib).1 := by ring
          _ = (c ia).1 * ((c k).2 * (c ib).1) - (c ia).1 * (c k).2 * (c ib).1 := by
              rw [x2, x1]
          _ = 0 := by ring
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hk1
      · exact h'
  have hd0 : d ≠ 0 := by
    intro h
    have := hdet_d_ne ia
    apply this; rw [h]; simp [det2]
  -- perpendicular direction
  set w' : ℤ × ℤ := (-d.2, d.1) with hw'
  have hg : 0 < Int.gcd w'.1 w'.2 := by
    apply Int.gcd_pos_iff.2
    by_contra hcon
    push Not at hcon
    apply hd0
    refine Prod.ext ?_ ?_
    · simpa [hw'] using hcon.2
    · simpa [hw'] using hcon.1
  set g : ℤ := (Int.gcd w'.1 w'.2 : ℤ) with hgdef
  have hgpos : 0 < g := Int.natCast_pos.2 hg
  obtain ⟨w1, hw1⟩ : g ∣ w'.1 := Int.gcd_dvd_left _ _
  obtain ⟨w2, hw2⟩ : g ∣ w'.2 := Int.gcd_dvd_right _ _
  have hcop : IsCoprime w1 w2 := by
    have := Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hg)
    have e1 : w'.1 / g = w1 := by rw [hw1]; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    have e2 : w'.2 / g = w2 := by rw [hw2]; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    rw [hgdef] at e1 e2
    rw [e1, e2] at this
    exact this
  have hdot : ∀ p : ℤ × ℤ, p.1 * w'.1 + p.2 * w'.2 = g * (p.1 * w1 + p.2 * w2) := by
    intro p; rw [hw1, hw2]; ring
  have hdet_eq : ∀ k, (c k).1 * w'.1 + (c k).2 * w'.2 = -det2 (c k) d := by
    intro k; simp only [hw']; unfold det2; ring
  have hk_ne : ∀ k, (c k).1 * w1 + (c k).2 * w2 ≠ 0 := by
    intro k h
    apply hdet_d_ne k
    have := hdet_eq k
    rw [hdot, h, mul_zero] at this
    linarith
  have hspd : ∀ k, (spd A (w1, w2) k).natAbs = ((c k).1 * w1 + (c k).2 * w2).natAbs := by
    intro k
    rcases hcor k with h | h
    · rw [h]; simp [spd]
    · rw [h]
      have e : (-((A k).1 * w1) + -((A k).2 * w2)) = -((A k).1 * w1 + (A k).2 * w2) := by ring
      simp only [spd, Prod.fst_neg, Prod.snd_neg, neg_mul]
      rw [e, Int.natAbs_neg]
  refine ⟨(w1, w2), hcop, fun k h => hk_ne k ?_, ia, ib, ?_, ?_⟩
  · have := hspd k
    rw [h] at this
    simpa using this.symm
  · intro h
    apply hab
    rw [h]; unfold det2; ring
  · rw [hspd, hspd]
    have : (c ia).1 * w1 + (c ia).2 * w2 = (c ib).1 * w1 + (c ib).2 * w2 := by
      have h0 : (c ia).1 * w'.1 + (c ia).2 * w'.2 - ((c ib).1 * w'.1 + (c ib).2 * w'.2) = 0 := by
        have : ((c ia).1 - (c ib).1) * w'.1 + ((c ia).2 - (c ib).2) * w'.2 = 0 := by
          simp only [hw', hd, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      rw [hdot, hdot] at h0
      have : g * ((c ia).1 * w1 + (c ia).2 * w2 - ((c ib).1 * w1 + (c ib).2 * w2)) = 0 := by
        linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hgpos.ne'
      · linarith
    rw [this]

/-- The merging lemma for two columns, in concrete form. -/
theorem merging_two {n : ℕ} (A : Fin n → ℤ × ℤ) (hnz : ∀ i, A i ≠ 0)
    (hrk : ∃ i j, det2 (A i) (A j) ≠ 0) :
    ∃ w : ℤ × ℤ, IsCoprime w.1 w.2 ∧ (∀ i, spd A w i ≠ 0) ∧
      (Finset.univ.image (fun i => (spd A w i).natAbs)).card + 1 ≤ n ∧
      (∀ M1 M2 : ℝ, IsML (Finset.univ.image (fun i => (spd A w i).natAbs)) M1 →
          IsML2 A M2 → M1 ≤ M2) := by
  obtain ⟨w, hw, hnz', i, j, hij, heq⟩ := exists_merge_dir A hnz hrk
  refine ⟨w, hw, hnz', ?_, ?_⟩
  · have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => (spd A w i).natAbs)
    have hlt : (Finset.univ.image (fun i => (spd A w i).natAbs)).card < n := by
      rcases lt_or_eq_of_le hle with h | h
      · simpa using h
      · exfalso
        have hinj := Finset.card_image_iff.1 h
        exact hij (hinj (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j))
          heq)
    omega
  · intro M1 M2 h1 h2
    have hm : IsMLM (Finset.univ.val.map (spd A w)) M1 := by
      rw [isMLM_iff_isML]
      have : absSet (Finset.univ.val.map (spd A w)) =
          Finset.univ.image (fun i => (spd A w i).natAbs) := by
        ext v; simp [absSet]
      rw [this]; exact h1
    exact ml_line_le A w hm h2


#print axioms lonelyM_congr
#print axioms isMLM_congr
#print axioms lonelyM_cons_of_mem
#print axioms isMLM_cons_of_mem
#print axioms isMLM_cons_neg
#print axioms lonelyM_iff_lonely
#print axioms isMLM_iff_isML
#print axioms isMLM_ladder_extra
#print axioms isML_ladder_extra
#print axioms lonely2_of_lonelyM
#print axioms ml_line_le
#print axioms exists_merge_dir
#print axioms merging_two

end LonelySpec
