/-
# The PARTITION reduction as a `PT` function (complexity layer, Stage 2)

Imports `CxLib` (which imports `CxCore`, `CxNP`), `LonelyNP`, `LonelyNPSharp`.

IMPORTANT STATUS NOTE.  `PT` is a *stand-in for polynomial time*: an inductive predicate on functions
of binary trees of naturals, each constructor being (on paper) a polynomial-time operation.  The
soundness statement "every `PT` function is polynomial-time on a Turing machine" is NOT formalised
(see `CxCore.lean`).  The NP-hardness of PARTITION (Karp, 1972) is NOT formalised either: `PARTITION`
below is only a language of encoded instances, and the statements say that it reduces, in `PT`, to
the lonely-runner decision problem.

Contents.
* `RedP.kI`, `kU`, `k0`: the three chain depths in closed form (`Nat.log`, `Nat.clog`).
* `Cki_eq`, `Cku_eq`, `Ck0_eq`: the closed forms equal the least-`k` definitions of `LonelyNP`
  (`Cki`, `Cku`, `Ck0`), with no lowest-terms or positivity side conditions.
* `RedP.core`, `RedP.red`: the list-level reduction map for fixed constants `K, p, q`.
* `RedP.core_toFinset` (the bridge): the output list is, as a finite set, exactly the speed set
  `(concreteDataS ...).V` whose correctness is `reduction_all_delta`.
* `PTime.red` and the size statements (`red_psize_poly`, `length_core`, ...).
* `partition_le_lonely`, `partition_le_LONELY`: PARTITION reduces to `LONELY` at every rational
  `δ ∈ (0, 1/2)`; `partition_gap_strict`: the strict gap version (instance scaled by `q`).
-/
import LRSpectrumFull.CxLib
import LRSpectrumFull.LonelyNPSharp

namespace LonelyCx

open LonelyNP LonelyNPSharp

/-! ## 0. Instances and languages -/

/-- PARTITION on lists of naturals: signs `σ_i = ±1` with `∑ σ_i a_i = 0`, `a_i = l.getD (i-1) 0`.
Karp's problem (positive integers) is the restriction to lists with positive entries; zero entries
are allowed here and do not affect the reduction.  NP-hardness of PARTITION is NOT formalised. -/
def PARTITION : Set (List ℕ) := {l | PartitionYes (fun i => l.getD (i - 1) 0) l.length}

/-- Lonely-runner decision problem at the fixed threshold `δ`: distinct positive speeds that are
`δ`-lonely. -/
def LONELYδ (δ : ℚ) : Set (List ℕ) := {V | WFV V ∧ Lonely V.toFinset (δ : ℝ)}

/-- Strict yes-set: some time with all distances `> δ`. -/
def StrictYes (δ : ℚ) : Set (List ℕ) := {l | WFV l ∧ ∃ t : ℝ, ∀ v ∈ l, (δ : ℝ) < dist1 (t * v)}

/-- Strict no-set: not `δ`-lonely. -/
def NoStrict (δ : ℚ) : Set (List ℕ) := {l | WFV l ∧ ¬ Lonely l.toFinset (δ : ℝ)}

/-- A gap reduction: `f` is `PTime`, maps yes instances into `Yes` and no instances into `No`. -/
def GapRed {α β : Type} [Enc α] [Enc β] (A : Set α) (Yes No : Set β) : Prop :=
  ∃ f : α → β, PTime f ∧ ∀ a, (a ∈ A → f a ∈ Yes) ∧ (a ∉ A → f a ∈ No)

/-! ## 1. Depth equalities -/

theorem depthOf_eq_of_iff {P : ℕ → Prop} {c : ℕ} (h : ∀ k, P k ↔ c ≤ k) : depthOf P = c := by
  apply le_antisymm
  · exact Nat.sInf_le ((h c).2 le_rfl)
  · exact (h _).1 (depthOf_spec (P := P) ⟨c, (h c).2 le_rfl⟩)

namespace RedP

/-- Closed-form depths. -/
def kI (K p q mo : ℕ) : ℕ := Nat.log (K + 2) (p * (K + 1) * mo / q)
def kU (K p q T : ℕ) : ℕ := Nat.clog (K + 2) ((2 * (K + 1) * T * p + q - 1) / q)
def k0 (K p q mmax : ℕ) : ℕ := Nat.clog (K + 2) (p * p * K * (K + 1) ^ 3 * mmax / q + 1)

theorem Cki_eq (K p q m : ℕ) (a : ℕ → ℕ) (i : ℕ) (hq : 0 < q) :
    Cki K p q m a i = kI K p q (Cmo K q m a i) := by
  unfold Cki kI
  apply depthOf_eq_of_iff
  intro k
  set mo := Cmo K q m a i with hmo
  have hgpos : (0 : ℝ) < ((K : ℝ) + 2) ^ k := by positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (Ceps p q / ((K : ℝ) + 2) ^ k * ((K : ℝ) + 1) * (mo : ℝ) < (K : ℝ) + 2) ↔
      p * (K + 1) * mo < (K + 2) ^ (k + 1) * q := by
    unfold Ceps
    have e : (p : ℝ) / q / ((K : ℝ) + 2) ^ k * ((K : ℝ) + 1) * mo =
        (p * ((K : ℝ) + 1) * mo) / (q * ((K : ℝ) + 2) ^ k) := by field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    have e2 : ((K : ℝ) + 2) * (q * ((K : ℝ) + 2) ^ k) = (((K + 2) ^ (k + 1) * q : ℕ) : ℝ) := by
      push_cast; ring
    have e3 : (p : ℝ) * ((K : ℝ) + 1) * mo = ((p * (K + 1) * mo : ℕ) : ℝ) := by push_cast; ring
    rw [e2, e3]
    exact Nat.cast_lt
  rw [h1, ← Nat.div_lt_iff_lt_mul hq]
  by_cases hY : p * (K + 1) * mo / q = 0
  · rw [hY]; simp [Nat.log_zero_right]
  · rw [← Nat.log_lt_iff_lt_pow (by omega) hY]; omega

theorem Cku_eq (K p q m : ℕ) (a : ℕ → ℕ) (hq : 0 < q) :
    Cku K p q m a = kU K p q (CT q m a) := by
  unfold Cku kU
  apply depthOf_eq_of_iff
  intro k
  have hT0 : 0 < CT q m a := by unfold CT; omega
  have hT : (0 : ℝ) < (CT q m a : ℝ) := by exact_mod_cast hT0
  have hgpos : (0 : ℝ) < ((K : ℝ) + 2) ^ k := by positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (Ceps p q / ((K : ℝ) + 2) ^ k ≤ 1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ))) ↔
      2 * (K + 1) * CT q m a * p ≤ (K + 2) ^ k * q := by
    unfold Ceps
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e2 : 1 * ((q : ℝ) * ((K : ℝ) + 2) ^ k) = (((K + 2) ^ k * q : ℕ) : ℝ) := by
      push_cast; ring
    have e3 : (p : ℝ) * (2 * ((K : ℝ) + 1) * (CT q m a : ℝ)) =
        ((2 * (K + 1) * CT q m a * p : ℕ) : ℝ) := by push_cast; ring
    rw [e2, e3]
    exact Nat.cast_le
  rw [h1, Nat.clog_le_iff_le_pow (by omega), Nat.div_le_iff_le_mul_add_pred hq]
  have : (K + 2) ^ k * q = q * (K + 2) ^ k := Nat.mul_comm _ _
  constructor
  · intro h; omega
  · intro h; omega

theorem Ck0_eq (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) :
    Ck0 K p q m a = k0 K p q (Cmo K q m a m) := by
  unfold Ck0 k0
  apply depthOf_eq_of_iff
  intro k
  set mo := Cmo K q m a m with hmo
  have hmo0 : 0 < mo := Cmo_pos K q m a m
  have hgpos : (0 : ℝ) < ((K : ℝ) + 2) ^ k := by positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hmor : (0 : ℝ) < mo := by exact_mod_cast hmo0
  have h1 : (Ceps p q / ((K : ℝ) + 2) ^ k <
      1 / ((p : ℝ) * K * ((K : ℝ) + 1) ^ 3 * (mo : ℝ))) ↔
      p * p * K * (K + 1) ^ 3 * mo < (K + 2) ^ k * q := by
    unfold Ceps
    rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have e2 : 1 * ((q : ℝ) * ((K : ℝ) + 2) ^ k) = (((K + 2) ^ k * q : ℕ) : ℝ) := by
      push_cast; ring
    have e3 : (p : ℝ) * ((p : ℝ) * K * ((K : ℝ) + 1) ^ 3 * (mo : ℝ)) =
        ((p * p * K * (K + 1) ^ 3 * mo : ℕ) : ℝ) := by push_cast; ring
    rw [e2, e3]
    exact Nat.cast_lt
  rw [h1, ← Nat.div_lt_iff_lt_mul hq, Nat.clog_le_iff_le_pow (by omega)]
  omega

/-! ## 2. The list-level map -/

/-- `T = A + q`. -/
def Tf (q : ℕ) (a : List ℕ) : ℕ := a.sum + q
/-- `κ = 2K(K+2)(K+1) m!`, with `m!` as a product over a list. -/
def kap (K : ℕ) (a : List ℕ) : ℕ :=
  2 * K * (K + 2) * (K + 1) * ((List.range a.length).map (· + 1)).prod
/-- `m_{j+1} = T κ (j+1) + 1`. -/
def moAt (K q : ℕ) (a : List ℕ) (j : ℕ) : ℕ := Tf q a * (kap K a * (j + 1)) + 1
/-- The list `m_1, …, m_m`. -/
def moL (K q : ℕ) (a : List ℕ) : List ℕ := (List.range a.length).map (moAt K q a)
/-- `L = ∏ m_i`. -/
def Lf (K q : ℕ) (a : List ℕ) : ℕ := (moL K q a).prod
/-- `c = M L / m_i`. -/
def ccAt (K q : ℕ) (a : List ℕ) (mi : ℕ) : ℕ := (K + 1) * Lf K q a / mi
/-- `u = L + ∑ β_i c_i`, `β_i = a_i κ i`. -/
def uf (K q : ℕ) (a : List ℕ) : ℕ :=
  Lf K q a + (((List.range a.length).zip a).map fun x =>
    x.2 * (kap K a * (x.1 + 1)) * ccAt K q a (moAt K q a x.1)).sum

/-- `B(c,k)` as a list. -/
def chain (K c k : ℕ) : List ℕ :=
  (powList (K + 2) k).flatMap fun P => (List.range K).map fun j => c * (j + 1) * P

/-- The speed list for a nonempty instance (before deduplication). -/
def core (K p q : ℕ) (a : List ℕ) : List ℕ :=
  chain K (Lf K q a) (k0 K p q (Tf q a * (kap K a * a.length) + 1)) ++
    ((moL K q a).flatMap fun mi => chain K (ccAt K q a mi) (kI K p q mi)) ++
    chain K (uf K q a) (kU K p q (Tf q a))

/-- The reduction: the empty instance (a yes instance) goes to `[1]`. -/
def red (K p q : ℕ) (a : List ℕ) : List ℕ :=
  if a.length = 0 then [1] else dedupL (core K p q a)

/-- `a_i = a.getD (i-1) 0`. -/
def aaf (a : List ℕ) : ℕ → ℕ := fun i => a.getD (i - 1) 0

end RedP

/-! ## 3. The bridge to `concreteDataS` -/

theorem sum_Icc_list (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, f i = ((List.range m).map fun j => f (j + 1)).sum := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, List.range_succ]; simp

theorem prod_Icc_list (f : ℕ → ℕ) (m : ℕ) :
    ∏ i ∈ Finset.Icc 1 m, f i = ((List.range m).map fun j => f (j + 1)).prod := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, List.range_succ]; simp

namespace RedP

theorem fact_list (m : ℕ) : m.factorial = ((List.range m).map (· + 1)).prod := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.factorial_succ, ih, List.range_succ]; simp [mul_comm]

theorem CA_eq (a : List ℕ) : CA a.length (aaf a) = a.sum := by
  unfold CA aaf
  rw [sum_Icc_list]
  simp only [Nat.add_sub_cancel]
  rw [map_getD_range]

theorem CT_eq (q : ℕ) (a : List ℕ) : CT q a.length (aaf a) = Tf q a := by
  unfold CT Tf; rw [CA_eq]

theorem Ckap_eq (K : ℕ) (a : List ℕ) : Ckap K a.length = kap K a := by
  unfold Ckap kap
  congr 1
  exact fact_list a.length

theorem Cmo_succ (K q : ℕ) (a : List ℕ) (j : ℕ) :
    Cmo K q a.length (aaf a) (j + 1) = moAt K q a j := by
  unfold Cmo moAt; rw [CT_eq, Ckap_eq]

theorem Cmo_eq (K q : ℕ) (a : List ℕ) (i : ℕ) (hi : 1 ≤ i) :
    Cmo K q a.length (aaf a) i = moAt K q a (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simpa using Cmo_succ K q a j

theorem Cmo_len (K q : ℕ) (a : List ℕ) :
    Cmo K q a.length (aaf a) a.length = Tf q a * (kap K a * a.length) + 1 := by
  unfold Cmo; rw [CT_eq, Ckap_eq]

theorem L_eq (K q : ℕ) (a : List ℕ) :
    ∏ i ∈ Finset.Icc 1 a.length, Cmo K q a.length (aaf a) i = Lf K q a := by
  rw [prod_Icc_list]
  unfold Lf moL
  congr 1
  apply List.map_congr_left
  intro j _
  exact Cmo_succ K q a j

theorem cc_eq (K q : ℕ) (a : List ℕ) (i : ℕ) (hi : i ∈ Finset.Icc 1 a.length) :
    ccAt K q a (Cmo K q a.length (aaf a) i) =
      (K + 1) * ∏ j ∈ (Finset.Icc 1 a.length).erase i, Cmo K q a.length (aaf a) j := by
  unfold ccAt
  rw [← L_eq, ← Finset.mul_prod_erase _ _ hi, Nat.mul_left_comm,
    Nat.mul_div_cancel_left _ (Cmo_pos K q a.length (aaf a) i)]

theorem chain_toFinset (K c k : ℕ) : (chain K c k).toFinset = Bset K c k := by
  ext x
  simp only [chain, Bset, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range,
    powList, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨P, ⟨i, hi, rfl⟩, j, hj, rfl⟩
    exact ⟨(j + 1, i), ⟨⟨by omega, by omega⟩, hi⟩, rfl⟩
  · rintro ⟨⟨j, i⟩, ⟨⟨h1, h2⟩, hi⟩, rfl⟩
    exact ⟨(K + 2) ^ i, ⟨i, hi, rfl⟩, j - 1, by omega, by
      have : j - 1 + 1 = j := by omega
      simp [this]⟩

theorem mem_chain (K c k x : ℕ) : x ∈ chain K c k ↔ x ∈ Bset K c k := by
  rw [← chain_toFinset, List.mem_toFinset]

theorem core_toFinset' (K p q : ℕ) (a : List ℕ) (m : ℕ) (aa : ℕ → ℕ) (hm : m = a.length)
    (haa : aa = aaf a) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) (hm1 : 1 ≤ m)
    (hE : EHypS K (Ceps p q)) :
    (core K p q a).toFinset = (concreteDataS K p q m aa hK hp hq hm1 hE).V := by
  subst hm; subst haa
  set D := concreteDataS K p q a.length (aaf a) hK hp hq hm1 hE with hD
  have hL : D.L = Lf K q a := L_eq K q a
  have hk0 : D.k0 = k0 K p q (Tf q a * (kap K a * a.length) + 1) := by
    show Ck0 K p q a.length (aaf a) = _
    rw [Ck0_eq K p q _ _ hK hp hq, Cmo_len]
  have hki : ∀ i ∈ Finset.Icc 1 a.length, D.ki i = kI K p q (moAt K q a (i - 1)) := by
    intro i hi
    show Cki K p q a.length (aaf a) i = _
    rw [Cki_eq K p q _ _ i hq, Cmo_eq K q a i (Finset.mem_Icc.1 hi).1]
  have hku : D.ku = kU K p q (Tf q a) := by
    show Cku K p q a.length (aaf a) = _
    rw [Cku_eq K p q _ _ hq, CT_eq]
  have hcc : ∀ i ∈ Finset.Icc 1 a.length, D.cc i = ccAt K q a (moAt K q a (i - 1)) := by
    intro i hi
    rw [← Cmo_eq K q a i (Finset.mem_Icc.1 hi).1, cc_eq K q a i hi]
    rfl
  have hu : D.u = uf K q a := by
    show D.L + ∑ i ∈ Finset.Icc 1 a.length, D.β i * D.cc i = _
    rw [hL]
    unfold uf
    congr 1
    rw [Finset.sum_congr rfl (g := fun i => aaf a i * (kap K a * i) *
        ccAt K q a (moAt K q a (i - 1))) (fun i hi => by
      rw [hcc i hi]
      show Cbeta K a.length (aaf a) i * _ = _
      unfold Cbeta
      rw [Ckap_eq]), sum_Icc_list, zip_range_eq, List.map_map]
    congr 1
  have e1 : (chain K (Lf K q a) (k0 K p q (Tf q a * (kap K a * a.length) + 1))).toFinset =
      Bset K D.L D.k0 := by rw [chain_toFinset, hL, hk0]
  have e3 : (chain K (uf K q a) (kU K p q (Tf q a))).toFinset = Bset K D.u D.ku := by
    rw [chain_toFinset, hu, hku]
  have e2 : ((moL K q a).flatMap fun mi => chain K (ccAt K q a mi) (kI K p q mi)).toFinset =
      (Finset.Icc 1 a.length).biUnion (fun i => Bset K (D.cc i) (D.ki i)) := by
    ext x
    simp only [List.mem_toFinset, List.mem_flatMap, moL, List.mem_map, List.mem_range,
      Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨mi, ⟨j, hj, rfl⟩, hx⟩
      refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
      have hi : j + 1 ∈ Finset.Icc 1 a.length := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [hcc _ hi, hki _ hi]
      simpa [mem_chain] using hx
    · rintro ⟨i, ⟨h1, h2⟩, hx⟩
      have hi : i ∈ Finset.Icc 1 a.length := Finset.mem_Icc.2 ⟨h1, h2⟩
      rw [hcc _ hi, hki _ hi] at hx
      exact ⟨moAt K q a (i - 1), ⟨i - 1, by omega, rfl⟩, by simpa [mem_chain] using hx⟩
  have hV : D.V = Bset K D.L D.k0 ∪
      (Finset.Icc 1 a.length).biUnion (fun i => Bset K (D.cc i) (D.ki i)) ∪ Bset K D.u D.ku := rfl
  rw [hV, ← e1, ← e2, ← e3]
  simp only [core, List.toFinset_append]

theorem core_toFinset (K p q : ℕ) (a : List ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q)
    (hm : 1 ≤ a.length) (hE : EHypS K (Ceps p q)) :
    (core K p q a).toFinset =
      (concreteDataS K p q a.length (aaf a) hK hp hq hm hE).V :=
  core_toFinset' K p q a _ _ rfl rfl hK hp hq hm hE

end RedP

/-! ## 4. `PTime` of the map, and explicit size facts -/

section PTimeRed
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

theorem PTime.map' {f : α × β → γ} {l : α → List β} (hf : PTime f) (hl : PTime l) :
    PTime fun a => (l a).map fun b => f (a, b) :=
  (PTime.list_map hf).comp' (PTime.id'.pair' hl)

theorem PTime.flatMap' {f : α × β → List γ} {l : α → List β} (hf : PTime f) (hl : PTime l) :
    PTime fun a => (l a).flatMap fun b => f (a, b) :=
  (PTime.list_flatMap hf).comp' (PTime.id'.pair' hl)

end PTimeRed

namespace RedP

theorem ptime_Tf (q : ℕ) : PTime (Tf q) := PTime.list_sum.add' (PTime.const' q)

theorem ptime_range_map1 : PTime fun a : List ℕ => (List.range a.length).map (· + 1) :=
  (PTime.list_map1 (f := fun j : ℕ => j + 1) (PTime.id'.add' (PTime.const' 1))).comp'
    PTime.list_range_length

theorem ptime_kap (K : ℕ) : PTime (kap K) :=
  (PTime.const' (2 * K * (K + 2) * (K + 1))).mul' (PTime.list_prod.comp' ptime_range_map1)

theorem ptime_moAt (K q : ℕ) : PTime fun x : List ℕ × ℕ => moAt K q x.1 x.2 :=
  ((((ptime_Tf q).comp' PTime.fst').mul'
    (((ptime_kap K).comp' PTime.fst').mul' (PTime.snd'.add' (PTime.const' 1))))).add'
    (PTime.const' 1)

theorem ptime_moL (K q : ℕ) : PTime (moL K q) :=
  PTime.map' (ptime_moAt K q) PTime.list_range_length

theorem ptime_Lf (K q : ℕ) : PTime (Lf K q) := PTime.list_prod.comp' (ptime_moL K q)

theorem ptime_ccAt (K q : ℕ) : PTime fun x : List ℕ × ℕ => ccAt K q x.1 x.2 :=
  ((PTime.const' (K + 1)).mul' ((ptime_Lf K q).comp' PTime.fst')).div' PTime.snd'

theorem ptime_uf (K q : ℕ) : PTime (uf K q) := by
  have hf : PTime fun y : List ℕ × (ℕ × ℕ) =>
      y.2.2 * (kap K y.1 * (y.2.1 + 1)) * ccAt K q y.1 (moAt K q y.1 y.2.1) :=
    ((((PTime.snd'.comp' PTime.snd')).mul'
      (((ptime_kap K).comp' PTime.fst').mul'
        ((PTime.fst'.comp' PTime.snd').add' (PTime.const' 1))))).mul'
      ((ptime_ccAt K q).comp' (PTime.fst'.pair'
        ((ptime_moAt K q).comp' (PTime.fst'.pair' (PTime.fst'.comp' PTime.snd')))))
  exact (ptime_Lf K q).add' (PTime.list_sum.comp' (PTime.map' hf PTime.list_enum))

theorem ptime_chain {α : Type} [Enc α] (K : ℕ) {c k : α → ℕ} (hc : PTime c) (hk : PTime k)
    (hkb : PolyBdd psize k) : PTime fun a => chain K (c a) (k a) := by
  have hp : PTime fun a => LonelyCx.powList (K + 2) (k a) :=
    PTime.powList (PTime.const' (K + 2)) hk hkb
  have hf : PTime fun y : (α × ℕ) × ℕ => c y.1.1 * (y.2 + 1) * y.1.2 :=
    ((hc.comp' (PTime.fst'.comp' PTime.fst')).mul' (PTime.snd'.add' (PTime.const' 1))).mul'
      (PTime.snd'.comp' PTime.fst')
  have hm : PTime fun z : α × ℕ => (List.range K).map fun j => c z.1 * (j + 1) * z.2 :=
    PTime.map' hf (PTime.const' (List.range K))
  exact PTime.flatMap' hm hp

theorem kI_eq_nlog (K p q mo : ℕ) : kI K p q mo = nlog (K + 2) (p * (K + 1) * mo / q) :=
  (nlog_eq _ _ (by omega)).symm
theorem kU_eq_nclog (K p q T : ℕ) :
    kU K p q T = nclog (K + 2) ((2 * (K + 1) * T * p + q - 1) / q) :=
  (nclog_eq _ _ (by omega)).symm
theorem k0_eq_nclog (K p q mm : ℕ) :
    k0 K p q mm = nclog (K + 2) (p * p * K * (K + 1) ^ 3 * mm / q + 1) :=
  (nclog_eq _ _ (by omega)).symm

/-- Each depth is at most the bit length of its argument (`kI`), resp. one more (`kU`, `k0`). -/
theorem kI_le (K p q mo : ℕ) : kI K p q mo ≤ Nat.size (p * (K + 1) * mo / q) := by
  rw [kI_eq_nlog]; exact nlog_le _ _
theorem kU_le (K p q T : ℕ) : kU K p q T ≤ Nat.size ((2 * (K + 1) * T * p + q - 1) / q) + 1 := by
  rw [kU_eq_nclog]; exact nclog_le _ _
theorem k0_le (K p q mm : ℕ) :
    k0 K p q mm ≤ Nat.size (p * p * K * (K + 1) ^ 3 * mm / q + 1) + 1 := by
  rw [k0_eq_nclog]; exact nclog_le _ _

theorem ptime_kI {α : Type} [Enc α] (K p q : ℕ) {mo : α → ℕ} (hmo : PTime mo) :
    PTime (fun a => kI K p q (mo a)) ∧ PolyBdd psize (fun a => kI K p q (mo a)) := by
  have hY : PTime fun a => p * (K + 1) * mo a / q :=
    (((PTime.const' p).mul' (PTime.const' (K + 1))).mul' hmo).div' (PTime.const' q)
  refine ⟨(PTime.nlog (PTime.const' (K + 2)) hY).of_eq fun a => (kI_eq_nlog K p q (mo a)).symm,
    PolyBdd.of_le_psize hY 0 fun a => ?_⟩
  have := kI_le K p q (mo a)
  show _ ≤ Nat.size _ + 1 + 0
  omega

theorem ptime_kU {α : Type} [Enc α] (K p q : ℕ) {T : α → ℕ} (hT : PTime T) :
    PTime (fun a => kU K p q (T a)) ∧ PolyBdd psize (fun a => kU K p q (T a)) := by
  have hY : PTime fun a => (2 * (K + 1) * T a * p + q - 1) / q :=
    ((((((PTime.const' (2 * (K + 1))).mul' hT).mul' (PTime.const' p)).add' (PTime.const' q)).sub'
      (PTime.const' 1))).div' (PTime.const' q)
  refine ⟨(PTime.nclog (PTime.const' (K + 2)) hY).of_eq fun a => (kU_eq_nclog K p q (T a)).symm,
    PolyBdd.of_le_psize hY 0 fun a => ?_⟩
  have := kU_le K p q (T a)
  show _ ≤ Nat.size _ + 1 + 0
  omega

theorem ptime_k0 {α : Type} [Enc α] (K p q : ℕ) {mm : α → ℕ} (hm : PTime mm) :
    PTime (fun a => k0 K p q (mm a)) ∧ PolyBdd psize (fun a => k0 K p q (mm a)) := by
  have hY : PTime fun a => p * p * K * (K + 1) ^ 3 * mm a / q + 1 :=
    (((PTime.const' (p * p * K * (K + 1) ^ 3)).mul' hm).div' (PTime.const' q)).add' (PTime.const' 1)
  refine ⟨(PTime.nclog (PTime.const' (K + 2)) hY).of_eq fun a => (k0_eq_nclog K p q (mm a)).symm,
    PolyBdd.of_le_psize hY 0 fun a => ?_⟩
  have := k0_le K p q (mm a)
  show _ ≤ Nat.size _ + 1 + 0
  omega

theorem ptime_mmax (K q : ℕ) :
    PTime fun a : List ℕ => Tf q a * (kap K a * a.length) + 1 :=
  (((ptime_Tf q).mul' ((ptime_kap K).mul' PTime.list_length))).add' (PTime.const' 1)

theorem ptime_core (K p q : ℕ) : PTime (core K p q) := by
  have hA : PTime fun a : List ℕ => chain K (Lf K q a)
      (k0 K p q (Tf q a * (kap K a * a.length) + 1)) :=
    ptime_chain K (ptime_Lf K q) (ptime_k0 K p q (ptime_mmax K q)).1
      (ptime_k0 K p q (ptime_mmax K q)).2
  have hI := ptime_kI K p q (PTime.snd' (α := List ℕ) (β := ℕ))
  have hf : PTime fun x : List ℕ × ℕ => chain K (ccAt K q x.1 x.2) (kI K p q x.2) :=
    ptime_chain K (ptime_ccAt K q) hI.1 hI.2
  have hB := PTime.flatMap' hf (ptime_moL K q)
  have hU := ptime_kU K p q (ptime_Tf q)
  have hC : PTime fun a : List ℕ => chain K (uf K q a) (kU K p q (Tf q a)) :=
    ptime_chain K (ptime_uf K q) hU.1 hU.2
  exact PTime.list_append.comp' ((PTime.list_append.comp' (hA.pair' hB)).pair' hC)

theorem ptime_red (K p q : ℕ) : PTime (red K p q) := by
  have hc : PTime fun a : List ℕ => decide (a.length = 0) :=
    PTime.list_length.beq' (PTime.const' 0)
  have := PTime.ite' hc (PTime.const' [1]) (PTime.dedupL.comp' (ptime_core K p q))
  refine this.of_eq fun a => ?_
  by_cases h : a.length = 0 <;> simp [red, h]

/-! ### explicit size facts -/

/-- The output of `red` has encoding size polynomial in that of the input (from `PT.size_le`). -/
theorem red_psize_poly (K p q : ℕ) : ∃ c : ℕ, ∀ a : List ℕ, psize (red K p q a) ≤ (psize a + c) ^ c :=
  (ptime_red K p q).psize_le

/-- The same for every intermediate number of the construction. -/
theorem intermediates_poly (K p q : ℕ) :
    (∃ c : ℕ, ∀ a : List ℕ, psize (Tf q a) ≤ (psize a + c) ^ c) ∧
    (∃ c : ℕ, ∀ a : List ℕ, psize (kap K a) ≤ (psize a + c) ^ c) ∧
    (∃ c : ℕ, ∀ a : List ℕ, psize (moL K q a) ≤ (psize a + c) ^ c) ∧
    (∃ c : ℕ, ∀ a : List ℕ, psize (Lf K q a) ≤ (psize a + c) ^ c) ∧
    (∃ c : ℕ, ∀ a : List ℕ, psize (uf K q a) ≤ (psize a + c) ^ c) ∧
    (∃ c : ℕ, ∀ a : List ℕ, psize (core K p q a) ≤ (psize a + c) ^ c) ∧
    (∃ c : ℕ, ∀ a : List ℕ, k0 K p q (Tf q a * (kap K a * a.length) + 1) ≤ (psize a + c) ^ c) ∧
    (∃ c : ℕ, ∀ a : List ℕ, kU K p q (Tf q a) ≤ (psize a + c) ^ c) ∧
    (∃ c : ℕ, ∀ a : List ℕ, psize ((moL K q a).map (kI K p q)) ≤ (psize a + c) ^ c) := by
  have hk : PTime (fun mo : ℕ => kI K p q mo) := (ptime_kI K p q (PTime.id' (α := ℕ))).1
  have h9 := ((PTime.list_map1 hk).comp' (ptime_moL K q)).psize_le
  exact ⟨(ptime_Tf q).psize_le, (ptime_kap K).psize_le, (ptime_moL K q).psize_le,
    (ptime_Lf K q).psize_le, (ptime_uf K q).psize_le, (ptime_core K p q).psize_le,
    (ptime_k0 K p q (ptime_mmax K q)).2, (ptime_kU K p q (ptime_Tf q)).2, h9⟩

theorem length_chain (K c k : ℕ) : (chain K c k).length = K * (k + 1) := by
  simp [chain, List.length_flatMap, powList, Function.comp_def, List.sum_replicate, Nat.mul_comm]

theorem dedupL_length_le (l : List ℕ) : (dedupL l).length ≤ l.length := by
  rw [dedupL_eq, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- `|V|` is at most `K (k₀+1) + ∑ K (k_i+1) + K (k_u+1)`. -/
theorem length_red_le (K p q : ℕ) (a : List ℕ) (ha : a.length ≠ 0) :
    (red K p q a).length ≤ K * (k0 K p q (Tf q a * (kap K a * a.length) + 1) + 1) +
      ((moL K q a).map fun mi => K * (kI K p q mi + 1)).sum + K * (kU K p q (Tf q a) + 1) := by
  unfold red
  rw [if_neg ha]
  refine (dedupL_length_le _).trans ?_
  simp only [core, List.length_append, length_chain, List.length_flatMap]
  omega

/-! ### positivity -/

theorem Lf_pos (K q : ℕ) (a : List ℕ) : 0 < Lf K q a := by
  unfold Lf moL
  apply List.prod_pos
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
  exact Nat.succ_pos _

theorem ccAt_pos (K q : ℕ) (a : List ℕ) (mi : ℕ) (hmi : mi ∈ moL K q a) : 0 < ccAt K q a mi := by
  have hpos : 0 < mi := by
    unfold moL at hmi
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hmi
    exact Nat.succ_pos _
  unfold ccAt
  apply Nat.div_pos _ hpos
  have h1 : mi ≤ Lf K q a := Nat.le_of_dvd (Lf_pos K q a) (List.dvd_prod hmi)
  have := Lf_pos K q a
  nlinarith

theorem chain_pos (K c k : ℕ) (hc : 0 < c) (x : ℕ) (hx : x ∈ chain K c k) : 0 < x := by
  simp only [chain, List.mem_flatMap, List.mem_map, List.mem_range, powList] at hx
  obtain ⟨P, ⟨i, _, rfl⟩, j, _, rfl⟩ := hx
  positivity

theorem core_pos (K p q : ℕ) (a : List ℕ) (x : ℕ) (hx : x ∈ core K p q a) : 0 < x := by
  simp only [core, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (hx | ⟨mi, hmi, hx⟩) | hx
  · exact chain_pos _ _ _ (Lf_pos K q a) x hx
  · exact chain_pos _ _ _ (ccAt_pos K q a mi hmi) x hx
  · refine chain_pos _ _ _ ?_ x hx
    unfold uf
    have := Lf_pos K q a
    omega

theorem red_wfv (K p q : ℕ) (a : List ℕ) : WFV (red K p q a) := by
  unfold red
  split_ifs with h
  · exact ⟨by simp, by simp⟩
  · exact ⟨dedupL_nodup _, fun v hv => core_pos K p q a v ((dedupL_mem _ _).1 hv)⟩

theorem red_toFinset (K p q : ℕ) (a : List ℕ) (h : a.length ≠ 0) :
    (red K p q a).toFinset = (core K p q a).toFinset := by
  unfold red; rw [if_neg h, dedupL_toFinset]

end RedP

/-! ## 5. The reductions -/

theorem dist1_half : dist1 (1 / 2 : ℝ) = 1 / 2 := by
  have h : round (1 / 2 : ℝ) = 1 := by
    rw [round_eq]; norm_num
  unfold dist1
  rw [h]
  norm_num [abs_of_neg]

/-- The single speed `1` is `δ`-lonely (strictly) for `δ < 1/2`. -/
theorem one_lonely (δ : ℝ) (h : δ < 1 / 2) :
    ∃ t : ℝ, ∀ v ∈ ([1] : List ℕ).toFinset, δ < dist1 (t * v) := by
  refine ⟨1 / 2, fun v hv => ?_⟩
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hv
  subst hv
  simp only [Nat.cast_one, mul_one]
  rw [dist1_half]; exact h

theorem getD_map_mul (q n : ℕ) (a : List ℕ) : (a.map (q * ·)).getD n 0 = q * a.getD n 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases a[n]? with _ | x <;> simp

theorem empty_mem_PARTITION : ([] : List ℕ) ∈ PARTITION := ⟨fun _ => 1, by simp, by simp⟩

/-- **Stage 2.  PARTITION reduces to LONELY at every rational `δ ∈ (0, 1/2)`**, by a many-one
reduction realised in `PT` (`RedP.red K p q` for the constants `K, p, q` of `reduction_all_delta`). -/
theorem partition_le_lonely (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    PolyRed PARTITION (LONELYδ δ) := by
  obtain ⟨K, p, q, hK, hp, hq, hE, hδ, hcorr⟩ := reduction_all_delta δ h0 h1
  have h1r : (δ : ℝ) < 1 / 2 := by
    have : ((δ : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using this
  refine ⟨RedP.red K p q, RedP.ptime_red K p q, fun a => ?_⟩
  by_cases ha : a.length = 0
  · have ha' : a = [] := List.length_eq_zero_iff.1 ha
    subst ha'
    have hlon : RedP.red K p q [] ∈ LONELYδ δ := by
      refine ⟨RedP.red_wfv K p q [], ?_⟩
      obtain ⟨t, ht⟩ := one_lonely (δ : ℝ) h1r
      exact ⟨t, fun v hv => by
        have : v ∈ ([1] : List ℕ).toFinset := by simpa [RedP.red] using hv
        exact (ht v this).le⟩
    exact ⟨fun _ => hlon, fun _ => empty_mem_PARTITION⟩
  · have hm : 1 ≤ a.length := by omega
    have key := hcorr a.length hm (RedP.aaf a)
    have hfin : (RedP.red K p q a).toFinset =
        (concreteDataS K p q a.length (RedP.aaf a) hK hp hq hm hE).V := by
      rw [RedP.red_toFinset K p q a ha, RedP.core_toFinset K p q a hK hp hq hm hE]
    constructor
    · intro hy
      refine ⟨RedP.red_wfv K p q a, ?_⟩
      rw [hfin]; exact key.2 hy
    · rintro ⟨_, hl⟩
      rw [hfin] at hl
      exact key.1 hl

/-- Through `LInst`: the instance is `(speeds, num, den)` with the fixed threshold
`δ = num/den` of the problem `LONELY` of `CxNP`. -/
theorem partition_le_LONELY (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃ f : List ℕ → LInst, PTime f ∧ (∀ a, (f a).2 = (δ.num.toNat, δ.den)) ∧
      ∀ a, a ∈ PARTITION ↔ f a ∈ LONELY := by
  obtain ⟨f, hf, hfe⟩ := partition_le_lonely δ h0 h1
  refine ⟨fun a => (f a, δ.num.toNat, δ.den), ?_, fun a => rfl, fun a => ?_⟩
  · exact hf.pair' (PTime.const' (δ.num.toNat, δ.den))
  · have hnum : ((δ.num.toNat : ℕ) : ℝ) / (δ.den : ℝ) = (δ : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      have : ((δ.num.toNat : ℕ) : ℤ) = δ.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 h0.le)
      exact_mod_cast this
    rw [hfe a]
    show _ ↔ WFV (f a) ∧ 0 < δ.den ∧ Lonely (f a).toFinset ((δ.num.toNat : ℝ) / (δ.den : ℝ))
    rw [hnum]
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨h2, δ.den_pos, h3⟩
    · rintro ⟨h2, _, h3⟩; exact ⟨h2, h3⟩

theorem partition_polyRed_LONELY (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    PolyRed PARTITION LONELY := by
  obtain ⟨f, hf, _, hfe⟩ := partition_le_LONELY δ h0 h1
  exact ⟨f, hf, hfe⟩

/-- **Stage 2, strict gap version.**  The map scales the instance by `q` and applies `red`:
a yes instance goes to a list of distinct positive speeds with a time at which every distance
is `> δ` (so the lonely-runner value exceeds `δ`); a no instance goes to a list that is not
`δ`-lonely (so the value is below `δ`). -/
theorem partition_gap_strict (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    GapRed PARTITION (StrictYes δ) (NoStrict δ) := by
  obtain ⟨K, p, q, hK, hp, hq, hE, hδ, hs⟩ := strict_all_delta δ h0 h1
  have h1r : (δ : ℝ) < 1 / 2 := by
    have : ((δ : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using this
  refine ⟨fun a => RedP.red K p q (a.map (q * ·)),
    (RedP.ptime_red K p q).comp' (PTime.list_map1
      ((PTime.const' q).mul' (PTime.id' (α := ℕ)))), fun a => ?_⟩
  by_cases ha : a.length = 0
  · have ha' : a = [] := List.length_eq_zero_iff.1 ha
    subst ha'
    refine ⟨fun _ => ⟨RedP.red_wfv K p q _, ?_⟩, fun h => absurd empty_mem_PARTITION h⟩
    obtain ⟨t, ht⟩ := one_lonely (δ : ℝ) h1r
    exact ⟨t, fun v hv => ht v (by simpa [RedP.red] using hv)⟩
  · have hm : 1 ≤ a.length := by omega
    have hlen : (a.map (q * ·)).length ≠ 0 := by simpa using ha
    have key := hs a.length hm (RedP.aaf a)
    have hfin : (RedP.red K p q (a.map (q * ·))).toFinset =
        (concreteDataS K p q a.length (fun i => q * RedP.aaf a i) hK hp hq hm hE).V := by
      rw [RedP.red_toFinset K p q _ hlen]
      exact RedP.core_toFinset' K p q (a.map (q * ·)) a.length (fun i => q * RedP.aaf a i)
        (by simp) (by funext i; exact (getD_map_mul q (i - 1) a).symm) hK hp hq hm hE
    constructor
    · intro hy
      refine ⟨RedP.red_wfv K p q _, ?_⟩
      obtain ⟨t, ht⟩ := key.1 hy
      exact ⟨t, fun v hv => ht v (by rw [← hfin]; exact List.mem_toFinset.2 hv)⟩
    · intro hn
      refine ⟨RedP.red_wfv K p q _, ?_⟩
      rw [hfin]; exact key.2 hn

/-! ## 6. Checks against the targets of D106 (delta = 1/4, 1/3, 2/7) -/

#eval (RedP.red 2 1 12 [3, 5, 8]).length
#eval (RedP.red 2 1 12 [3, 5, 8]).sum
#eval (RedP.red 2 1 12 [3, 5, 8]).foldr max 0
#eval (RedP.moL 2 12 [3, 5, 8])
#eval (RedP.moL 2 12 [3, 5, 8]).map (RedP.kI 2 1 12)
#eval RedP.kU 2 1 12 (RedP.Tf 12 [3, 5, 8])
#eval RedP.k0 2 1 12 (RedP.Tf 12 [3, 5, 8] * (RedP.kap 2 [3, 5, 8] * 3) + 1)
#eval (RedP.red 2 1 12 [1, 2]).length
#eval (RedP.red 2 1 12 [1, 2]).sum
#eval (RedP.moL 2 12 [1, 2]).map (RedP.kI 2 1 12)
#eval RedP.kU 2 1 12 (RedP.Tf 12 [1, 2])
#eval RedP.k0 2 1 12 (RedP.Tf 12 [1, 2] * (RedP.kap 2 [1, 2] * 2) + 1)
#eval (RedP.red 1 1 6 [1, 1]).length
#eval (RedP.red 1 1 6 [1, 1]).sum
#eval (RedP.moL 1 6 [1, 1]).map (RedP.kI 1 1 6)
#eval RedP.kU 1 1 6 (RedP.Tf 6 [1, 1])
#eval RedP.k0 1 1 6 (RedP.Tf 6 [1, 1] * (RedP.kap 1 [1, 1] * 2) + 1)
#eval (RedP.red 2 1 21 [2, 2, 4]).length
#eval (RedP.red 2 1 21 [2, 2, 4]).sum
#eval (RedP.moL 2 21 [2, 2, 4]).map (RedP.kI 2 1 21)
#eval RedP.kU 2 1 21 (RedP.Tf 21 [2, 2, 4])
#eval RedP.k0 2 1 21 (RedP.Tf 21 [2, 2, 4] * (RedP.kap 2 [2, 2, 4] * 3) + 1)


open RedP in
#print axioms Cki_eq
open RedP in
#print axioms Cku_eq
open RedP in
#print axioms Ck0_eq
open RedP in
#print axioms core_toFinset
open RedP in
#print axioms ptime_core
open RedP in
#print axioms ptime_red
open RedP in
#print axioms red_psize_poly
open RedP in
#print axioms intermediates_poly
open RedP in
#print axioms length_red_le
open RedP in
#print axioms red_wfv
#print axioms partition_le_lonely
#print axioms partition_le_LONELY
#print axioms partition_polyRed_LONELY
#print axioms partition_gap_strict

end LonelyCx
