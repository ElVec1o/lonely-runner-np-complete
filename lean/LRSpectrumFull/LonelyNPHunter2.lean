import LRSpectrumFull.LonelyNPSearch2

/-!
# Half arcs: a lower bound for the measure of `B v δ ∩ B w δ`

For speeds `v < w` put `g = gcd v w`, `a = v/g`, `b = w/g` and `κ = ⌈δ b⌉`.  The set `C` is the
union, over a family of `g κ` residues `m₀ ∈ [0, w)`, of the right half arc `[m₀/w, (m₀+δ)/w)`
and the mirrored left half arc `((w-m₀-δ)/w, (w-m₀)/w)` of the arc of `B w δ` about `m₀/w`
(resp. `(w-m₀)/w`).  The residues are those with `m₀ a ≡ -k (mod b)` for some `0 ≤ k < δ b`.

* `pair_half_arcs`: `C ⊆ B v δ ∩ B w δ ∩ [0,1)` and `|C| = 2 δ κ / b` (stated as a lower bound).
-/

open Finset MeasureTheory Set
open scoped Classical

namespace LonelyNP

lemma close_right (a b δ x m k i : ℝ) (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hk0 : 0 ≤ k)
    (hk : k < δ * b) (hrel : i * b - m * a = k) (hx1 : m ≤ x) (hx2 : x < m + δ) :
    |x * a / b - i| < δ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have e : x * a / b - i = ((x - m) * a - k) / b := by
    field_simp
    linarith
  rw [e, abs_div, abs_of_pos hb, div_lt_iff₀ hb, abs_lt]
  have h1 : 0 ≤ (x - m) * a := mul_nonneg (by linarith) ha.le
  have h2 : (x - m) * a < δ * a := mul_lt_mul_of_pos_right (by linarith) ha
  have h3 : δ * a ≤ δ * b := mul_le_mul_of_nonneg_left hab hδ.le
  constructor <;> nlinarith

lemma close_left (a b δ x m k i : ℝ) (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hk0 : 0 ≤ k)
    (hk : k < δ * b) (hrel : i * b - m * a = -k) (hx1 : m - δ < x) (hx2 : x < m) :
    |x * a / b - i| < δ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have e : x * a / b - i = ((x - m) * a + k) / b := by
    field_simp
    linarith
  rw [e, abs_div, abs_of_pos hb, div_lt_iff₀ hb, abs_lt]
  have h1 : (x - m) * a < 0 := mul_neg_of_neg_of_pos (by linarith) ha
  have h2 : -(δ * a) < (x - m) * a := by nlinarith
  have h3 : δ * a ≤ δ * b := mul_le_mul_of_nonneg_left hab hδ.le
  constructor <;> nlinarith

lemma dist1_lt_of_int (y : ℝ) (n : ℤ) {δ : ℝ} (h : |y - n| < δ) : dist1 y < δ :=
  lt_of_le_of_lt (dist1_le_abs_sub y n) h

/-- Right half arc about `m` is disjoint from the left half arc about `m'` (integers). -/
lemma RL_disj (m m' : ℤ) {δ x : ℝ} (hδ : δ ≤ 1 / 2) (h1 : (m : ℝ) ≤ x) (h2 : x < m + δ)
    (h3 : (m' : ℝ) - δ < x) (h4 : x < m') : False := by
  have hlt : m < m' := by exact_mod_cast lt_of_le_of_lt h1 h4
  have : ((m : ℝ) + 1) ≤ m' := by exact_mod_cast hlt
  linarith

lemma RR_disj (m m' : ℤ) {δ x : ℝ} (hδ : δ ≤ 1 / 2) (h1 : (m : ℝ) ≤ x) (h2 : x < m + δ)
    (h3 : (m' : ℝ) ≤ x) (h4 : x < m' + δ) : m = m' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : ((m : ℝ) + 1) ≤ m' := by exact_mod_cast hlt
    linarith
  · have : ((m' : ℝ) + 1) ≤ m := by exact_mod_cast hlt
    linarith

lemma LL_disj (m m' : ℤ) {δ x : ℝ} (hδ : δ ≤ 1 / 2) (h1 : (m : ℝ) - δ < x) (h2 : x < m)
    (h3 : (m' : ℝ) - δ < x) (h4 : x < m') : m = m' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : ((m : ℝ) + 1) ≤ m' := by exact_mod_cast hlt
    linarith
  · have : ((m' : ℝ) + 1) ≤ m := by exact_mod_cast hlt
    linarith

lemma int_small (x b k k' : ℤ) (hb : 0 < b) (h : x * b = k - k') (hk : 0 ≤ k) (hk' : 0 ≤ k')
    (hk1 : k < b) (hk1' : k' < b) : x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have : x ≤ -1 := by omega
    nlinarith
  · exact hx
  · have : 1 ≤ x := by omega
    nlinarith

/-- Residues: for `a`, `b` coprime, `1 < b`, every `k < b` has a residue `r < b` and an integer `i`
with `i b - r a = k`; the map `k ↦ r` is injective on `k < b`. -/
lemma residues (a b : ℕ) (hb : 1 < b) (hcop : Nat.Coprime a b) :
    ∃ r : ℕ → ℕ, ∀ k, k < b → r k < b ∧ ∃ i : ℤ, i * b - (r k : ℤ) * a = k := by
  have hbpos : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨A, P, hAP⟩ : ∃ A P : ℤ, (a : ℤ) * A = 1 + b * P := by
    refine ⟨Nat.gcdA a b, -Nat.gcdB a b, ?_⟩
    have := Nat.gcd_eq_gcd_ab a b
    rw [hcop] at this
    simp only [Nat.cast_one] at this
    linarith
  refine ⟨fun k => ((((b : ℤ) - k) * A) % b).toNat, fun k hk => ?_⟩
  have h0 : 0 ≤ (((b : ℤ) - k) * A) % b := Int.emod_nonneg _ hbpos.ne'
  have hlt : (((b : ℤ) - k) * A) % b < b := Int.emod_lt_of_pos _ hbpos
  have hcast : ((((((b : ℤ) - k) * A) % b).toNat : ℕ) : ℤ) = (((b : ℤ) - k) * A) % b :=
    Int.toNat_of_nonneg h0
  have hr : ((((b : ℤ) - k) * A) % b).toNat < b := by omega
  refine ⟨hr, ?_⟩
  show ∃ i : ℤ, i * b - ((((((b : ℤ) - k) * A) % b).toNat : ℕ) : ℤ) * a = k
  rw [hcast]
  set q := (((b : ℤ) - k) * A) / b with hq
  have h1 : (((b : ℤ) - k) * A) % b + b * q = ((b : ℤ) - k) * A := Int.emod_add_mul_ediv _ _
  refine ⟨1 + P * ((b : ℤ) - k) - a * q, ?_⟩
  linear_combination (-(a : ℤ)) * h1 + (-((b : ℤ) - k)) * hAP

/-- Right half arc about the centre `m / w`. -/
def Rarc (w : ℕ) (δ : ℝ) (m : ℕ) : Set ℝ := Set.Ico ((m : ℝ) / w) (((m : ℝ) + δ) / w)

/-- Left half arc about the centre `(w - m) / w`. -/
def Larc (w : ℕ) (δ : ℝ) (m : ℕ) : Set ℝ := Set.Ioo (((w : ℝ) - m - δ) / w) (((w : ℝ) - m) / w)

lemma mem_Rarc {w : ℕ} (hw : 0 < w) {δ : ℝ} {m : ℕ} {t : ℝ} :
    t ∈ Rarc w δ m ↔ (m : ℝ) ≤ t * w ∧ t * w < m + δ := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  unfold Rarc
  rw [Set.mem_Ico, div_le_iff₀ hwr, lt_div_iff₀ hwr]

lemma mem_Larc {w : ℕ} (hw : 0 < w) {δ : ℝ} {m : ℕ} {t : ℝ} :
    t ∈ Larc w δ m ↔ (w : ℝ) - m - δ < t * w ∧ t * w < w - m := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  unfold Larc
  rw [Set.mem_Ioo, div_lt_iff₀ hwr, lt_div_iff₀ hwr]

lemma vol_Rarc {w : ℕ} (hw : 0 < w) (δ : ℝ) (m : ℕ) :
    volume (Rarc w δ m) = ENNReal.ofReal (δ / w) := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  unfold Rarc
  rw [Real.volume_Ico]; congr 1; field_simp; ring

lemma vol_Larc {w : ℕ} (hw : 0 < w) (δ : ℝ) (m : ℕ) :
    volume (Larc w δ m) = ENNReal.ofReal (δ / w) := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  unfold Larc
  rw [Real.volume_Ioo]; congr 1; field_simp; ring

theorem pair_half_arcs (v w : ℕ) (hv : 0 < v) (hvw : v < w) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) :
    ∃ C : Set ℝ, MeasurableSet C ∧ C ⊆ B v δ ∩ B w δ ∧ C ⊆ Set.Ico 0 1 ∧
      2 * δ * (⌈δ * ((w / Nat.gcd v w : ℕ) : ℝ)⌉₊ : ℝ) / ((w / Nat.gcd v w : ℕ) : ℝ)
        ≤ (volume C).toReal := by
  have hgpos : 0 < Nat.gcd v w := Nat.gcd_pos_of_pos_left _ hv
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd v w := ⟨_, rfl⟩
  have hgpos' : 0 < Nat.gcd v w := hgpos
  rw [← hg] at hgpos ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = v / g := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = w / g := ⟨_, rfl⟩
  rw [← hb]
  have hcop : Nat.Coprime a b := by rw [ha, hb, hg]; exact Nat.coprime_div_gcd_div_gcd hgpos'
  have hva : v = g * a := by rw [ha, hg]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)).symm
  have hwb : w = g * b := by rw [hb, hg]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)).symm
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at hva; omega
    · exact h
  have hab : a < b := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left g h
    omega
  have hb1 : 1 < b := by omega
  have hw : 0 < w := by omega
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hbr : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have har : (0 : ℝ) < a := by exact_mod_cast hapos
  have habr : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hvr : (v : ℝ) = g * a := by exact_mod_cast hva
  have hwr' : (w : ℝ) = g * b := by exact_mod_cast hwb
  have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ⌈δ * (b : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hκ]
  have hκb : κ ≤ b := by
    rw [hκ]; apply Nat.ceil_le.2; nlinarith
  obtain ⟨r, hr⟩ := residues a b hb1 hcop
  let f : ℕ × ℕ → ℕ := fun p => r p.1 + b * p.2
  have hkκ : ∀ k, k < κ → (k : ℝ) < δ * b := fun k hk => by
    rw [hκ] at hk; exact Nat.lt_ceil.1 hk
  have hinj : Set.InjOn f ↑((Finset.range κ) ×ˢ (Finset.range g)) := by
    intro p hp q hq hpq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨hrp, ip, hip⟩ := hr p.1 (by omega)
    obtain ⟨hrq, iq, hiq⟩ := hr q.1 (by omega)
    have hbpos : 0 < b := by omega
    have hmod1 : (r p.1 + b * p.2) % b = r p.1 := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hrp
    have hmod2 : (r q.1 + b * q.2) % b = r q.1 := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hrq
    have hdiv1 : (r p.1 + b * p.2) / b = p.2 := by
      rw [Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt hrp, zero_add]
    have hdiv2 : (r q.1 + b * q.2) / b = q.2 := by
      rw [Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt hrq, zero_add]
    have hrr : r p.1 = r q.1 := by
      have := congrArg (· % b) hpq; simp only [f] at this; rw [hmod1, hmod2] at this; exact this
    have hss : p.2 = q.2 := by
      have := congrArg (· / b) hpq; simp only [f] at this; rw [hdiv1, hdiv2] at this; exact this
    have hkk : p.1 = q.1 := by
      rw [hrr] at hip
      have h3 : (ip - iq) * b = (p.1 : ℤ) - q.1 := by linarith
      have hp1b : (p.1 : ℤ) < b := by exact_mod_cast (by omega : p.1 < b)
      have hq1b : (q.1 : ℤ) < b := by exact_mod_cast (by omega : q.1 < b)
      have hbz : (0 : ℤ) < b := by exact_mod_cast hbpos
      have : ip - iq = 0 := int_small (ip - iq) b p.1 q.1 hbz h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp1b hq1b
      rw [this, zero_mul] at h3
      omega
    exact Prod.ext hkk hss
  obtain ⟨S, hSdef⟩ : ∃ S, S = ((Finset.range κ) ×ˢ (Finset.range g)).image f := ⟨_, rfl⟩
  have hcard : S.card = κ * g := by
    rw [hSdef, Finset.card_image_of_injOn hinj]; simp
  have hSlt : ∀ m ∈ S, m < w := by
    intro m hm
    rw [hSdef, Finset.mem_image] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    simp only [Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨hrp, -, -⟩ := hr p.1 (by omega)
    simp only [f]
    rw [hwb, Nat.mul_comm g b]
    have h1 : b * (p.2 + 1) ≤ b * g := Nat.mul_le_mul_left b hp.2
    rw [Nat.mul_add] at h1
    omega
  have hSprop : ∀ m ∈ S, ∃ (k : ℕ) (i : ℤ), (k : ℝ) < δ * b ∧ i * b - (m : ℤ) * a = k := by
    intro m hm
    rw [hSdef, Finset.mem_image] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    simp only [Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨-, i, hi⟩ := hr p.1 (by omega)
    refine ⟨p.1, i + p.2 * a, hkκ _ hp.1, ?_⟩
    simp only [f]
    push_cast
    linear_combination hi
  have hge1 : ∀ m ∈ S, (m : ℝ) + 1 ≤ w := fun m hm => by exact_mod_cast hSlt m hm
  have hRsub : ∀ m ∈ S, Rarc w δ m ⊆ B v δ ∩ B w δ := by
    intro m hm t ht
    rw [mem_Rarc hw] at ht
    obtain ⟨k, i, hk, hi⟩ := hSprop m hm
    have hi' : (i : ℝ) * b - m * a = k := by exact_mod_cast hi
    constructor
    · show dist1 (t * v) < δ
      have e : t * (v : ℝ) = (t * w) * a / b := by rw [hvr, hwr']; field_simp
      rw [e]
      exact dist1_lt_of_int _ i (close_right (a : ℝ) b δ (t * w) m k i har habr hδ
        (Nat.cast_nonneg _) hk hi' ht.1 ht.2)
    · show dist1 (t * w) < δ
      apply dist1_lt_of_int _ (m : ℤ)
      rw [abs_lt]; push_cast; constructor <;> linarith [ht.1, ht.2]
  have hLsub : ∀ m ∈ S, Larc w δ m ⊆ B v δ ∩ B w δ := by
    intro m hm t ht
    rw [mem_Larc hw] at ht
    obtain ⟨k, i, hk, hi⟩ := hSprop m hm
    have hi' : (i : ℝ) * b - m * a = k := by exact_mod_cast hi
    constructor
    · show dist1 (t * v) < δ
      have e : t * (v : ℝ) = (t * w) * a / b := by rw [hvr, hwr']; field_simp
      rw [e]
      have hrel : (((g : ℤ) * a - i : ℤ) : ℝ) * b - ((w : ℝ) - m) * a = -(k : ℝ) := by
        push_cast; rw [hwr']; linear_combination (-1 : ℝ) * hi'
      exact dist1_lt_of_int _ ((g : ℤ) * a - i) (close_left (a : ℝ) b δ (t * w) ((w : ℝ) - m) k _
        har habr hδ (Nat.cast_nonneg _) hk hrel ht.1 ht.2)
    · show dist1 (t * w) < δ
      apply dist1_lt_of_int _ ((w : ℤ) - m)
      rw [abs_lt]; push_cast; constructor <;> linarith [ht.1, ht.2]
  have hRI : ∀ m ∈ S, Rarc w δ m ⊆ Set.Ico 0 1 := by
    intro m hm t ht
    have h1 := hge1 m hm
    rw [mem_Rarc hw] at ht
    obtain ⟨h2, h3⟩ := ht
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    constructor
    · by_contra hneg; push Not at hneg; nlinarith
    · by_contra hneg; push Not at hneg; nlinarith
  have hLI : ∀ m ∈ S, Larc w δ m ⊆ Set.Ico 0 1 := by
    intro m hm t ht
    have h1 := hge1 m hm
    rw [mem_Larc hw] at ht
    obtain ⟨h2, h3⟩ := ht
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    constructor
    · by_contra hneg; push Not at hneg; nlinarith
    · by_contra hneg; push Not at hneg; nlinarith
  have hdR : Set.PairwiseDisjoint (↑S : Set ℕ) (Rarc w δ) := by
    intro m hm m' hm' hne
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    rw [mem_Rarc hw] at h1 h2
    apply hne
    have := RR_disj (m : ℤ) (m' : ℤ) hδ2 (x := t * w) (by exact_mod_cast h1.1)
      (by push_cast; exact h1.2) (by exact_mod_cast h2.1) (by push_cast; exact h2.2)
    exact_mod_cast this
  have hdL : Set.PairwiseDisjoint (↑S : Set ℕ) (Larc w δ) := by
    intro m hm m' hm' hne
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    rw [mem_Larc hw] at h1 h2
    apply hne
    have := LL_disj ((w : ℤ) - m) ((w : ℤ) - m') hδ2 (x := t * w) (by push_cast; exact h1.1)
      (by push_cast; exact h1.2) (by push_cast; exact h2.1) (by push_cast; exact h2.2)
    omega
  have hRLd : Disjoint (⋃ m ∈ S, Rarc w δ m) (⋃ m ∈ S, Larc w δ m) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    simp only [Set.mem_iUnion] at h1 h2
    obtain ⟨m, hm, h1⟩ := h1
    obtain ⟨m', hm', h2⟩ := h2
    rw [mem_Rarc hw] at h1
    rw [mem_Larc hw] at h2
    exact RL_disj (m : ℤ) ((w : ℤ) - m') hδ2 (x := t * w) (by exact_mod_cast h1.1)
      (by push_cast; exact h1.2) (by push_cast; exact h2.1) (by push_cast; exact h2.2)
  have hURm : MeasurableSet (⋃ m ∈ S, Rarc w δ m) :=
    Finset.measurableSet_biUnion S (fun m _ => measurableSet_Ico)
  have hULm : MeasurableSet (⋃ m ∈ S, Larc w δ m) :=
    Finset.measurableSet_biUnion S (fun m _ => measurableSet_Ioo)
  have hvR : volume (⋃ m ∈ S, Rarc w δ m) = ENNReal.ofReal (S.card * (δ / w)) := by
    rw [measure_biUnion_finset hdR (fun m _ => measurableSet_Ico)]
    rw [Finset.sum_congr rfl (fun m _ => vol_Rarc hw δ m), Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hvL : volume (⋃ m ∈ S, Larc w δ m) = ENNReal.ofReal (S.card * (δ / w)) := by
    rw [measure_biUnion_finset hdL (fun m _ => measurableSet_Ioo)]
    rw [Finset.sum_congr rfl (fun m _ => vol_Larc hw δ m), Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨(⋃ m ∈ S, Rarc w δ m) ∪ (⋃ m ∈ S, Larc w δ m), hURm.union hULm, ?_, ?_, ?_⟩
  · apply Set.union_subset
    · exact Set.iUnion₂_subset (fun m hm => hRsub m hm)
    · exact Set.iUnion₂_subset (fun m hm => hLsub m hm)
  · apply Set.union_subset
    · exact Set.iUnion₂_subset (fun m hm => hRI m hm)
    · exact Set.iUnion₂_subset (fun m hm => hLI m hm)
  · rw [measure_union hRLd hULm, hvR, hvL,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ.le hwr.le))]
    have hc : (S.card : ℝ) = κ * g := by exact_mod_cast hcard
    rw [hc, hwr']
    apply le_of_eq
    field_simp
    ring

end LonelyNP
