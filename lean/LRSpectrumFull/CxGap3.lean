/-
# The tail of the PT computability of the exponent-1/3 gap construction (Stage Z3, part 1)

Imports Mathlib, `CxGap2` (hence `CxGap`, `CxRed`, `CxLib`, `CxNP`, `CxCore`, `LonelyNP*`).

IMPORTANT STATUS NOTE.  `PT` is a *stand-in for polynomial time* (see `CxCore.lean`): that every `PT`
function is polynomial-time on a Turing machine is NOT formalised.  Everything below about `PTime` is
a statement in that stand-in algebra.

What this file does, in plain terms.

* `selMin l P`: the sum of the least element of the duplicate-free list `l` satisfying `P`; this is
  how a bounded search is written in `PT` (`ptime_selMin`).  It returns that element when it exists.
* `primesTo N`: a sieve by one filter (a number is kept when no other number of `[2, N+1]` divides
  it).  The `n`-th prime and the variable primes `pr C i` are read off it by counting
  (`primeAtIdx`, `varPrimes`), with `PTime` statements.
* `Mc`, `hc`: the parameters `M` and `h` of the construction (`Mp`, `hp` of `CxGap`) as `PT` maps.
* `Bc`: `B' = lcm(1, ..., 2C-1)` as a product of prime powers, equal to `Bp C`.
* `cfunC`: the integer `c_{r,q}` (`cfun`) as a bounded search.
-/
import Mathlib
import LRSpectrumFull.CxGap2

namespace LonelyCxGap

open LonelyCx LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. Bounded search in `PT` -/

/-- Sum of the elements `c` of `l` that satisfy `P` and have no smaller `P`-element in `l`. -/
def selMin (l : List ℕ) (P : ℕ → Bool) : ℕ :=
  (l.filter fun c => P c && decide ((l.filter fun d => P d && decide (d < c)).length = 0)).sum

lemma list_eq_singleton_of {l : List ℕ} {x : ℕ} (hnd : l.Nodup) (hmem : ∀ c, c ∈ l ↔ c = x) :
    l = [x] := by
  cases l with
  | nil => exact absurd ((hmem x).2 rfl) (by simp)
  | cons a t =>
    have ha : a = x := (hmem a).1 (by simp)
    cases t with
    | nil => simp [ha]
    | cons b t' =>
      have hb : b = x := (hmem b).1 (by simp)
      have := (List.nodup_cons.1 hnd).1
      exact (this (by simp [ha, hb])).elim

theorem selMin_eq {l : List ℕ} {P : ℕ → Bool} {x : ℕ} (hnd : l.Nodup) (hx : x ∈ l)
    (hP : P x = true) (hmin : ∀ d ∈ l, P d = true → x ≤ d) : selMin l P = x := by
  have hmem : ∀ c, c ∈ (l.filter fun c => P c &&
      decide ((l.filter fun d => P d && decide (d < c)).length = 0)) ↔ c = x := by
    intro c
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    constructor
    · rintro ⟨hc, hPc, hnone⟩
      have h1 := hmin c hc hPc
      by_contra hne
      exact hnone x hx (by simp [hP, lt_of_le_of_ne h1 (Ne.symm hne)])
    · rintro rfl
      refine ⟨hx, hP, fun a ha hh => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact absurd (hmin a ha hh.1) (not_le.2 hh.2)
  unfold selMin
  rw [list_eq_singleton_of (hnd.filter _) hmem]
  simp

theorem selMin_spec {l : List ℕ} {P : ℕ → Bool} (hnd : l.Nodup) (hex : ∃ x ∈ l, P x = true) :
    selMin l P ∈ l ∧ P (selMin l P) = true := by
  classical
  have h' : ∃ x, x ∈ l ∧ P x = true := hex
  have hx := Nat.find_spec h'
  have hm : ∀ d ∈ l, P d = true → Nat.find h' ≤ d := fun d hd hPd => Nat.find_min' h' ⟨hd, hPd⟩
  rw [selMin_eq hnd hx.1 hx.2 hm]
  exact hx

section PTsel
variable {α : Type} [Enc α]

theorem ptime_selMin {L : α → List ℕ} {P : α × ℕ → Bool} (hL : PTime L) (hP : PTime P) :
    PTime fun a => selMin (L a) (fun c => P (a, c)) := by
  have hc : PTime fun z : (α × ℕ) × ℕ => P (z.1.1, z.2) && decide (z.2 < z.1.2) := by
    have h1 : PTime fun z : (α × ℕ) × ℕ => P (z.1.1, z.2) :=
      hP.comp' ((PTime.fst'.comp' PTime.fst').pair' PTime.snd')
    have h2 : PTime fun z : (α × ℕ) × ℕ => decide (z.2 < z.1.2) :=
      (PTime.snd'.add' (PTime.const' 1)).ble' (PTime.snd'.comp' PTime.fst')
    exact h1.and' h2
  have hcnt : PTime fun y : α × ℕ =>
      ((L y.1).filter fun d => P (y.1, d) && decide (d < y.2)).length :=
    (PTime.list_count hc).comp' (PTime.id'.pair' (hL.comp' PTime.fst'))
  have hcond : PTime fun y : α × ℕ =>
      P y && decide (((L y.1).filter fun d => P (y.1, d) && decide (d < y.2)).length = 0) :=
    hP.and' (hcnt.beq' (PTime.const' 0))
  have hfil := ((PTime.list_filter hcond).comp' (PTime.id'.pair' hL))
  exact (PTime.list_sum.comp' hfil).of_eq fun a => rfl

end PTsel

/-! ## 2. The sieve -/

/-- `[2, 3, …, N+1]`. -/
def range2 (N : ℕ) : List ℕ := (List.range N).map (· + 2)

lemma mem_range2 (N x : ℕ) : x ∈ range2 N ↔ 2 ≤ x ∧ x ≤ N + 1 := by
  simp only [range2, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 2, by omega, by omega⟩

lemma range2_nodup (N : ℕ) : (range2 N).Nodup :=
  (List.nodup_range).map (fun a b h => by simpa using h)

/-- `m` has no divisor in `[2, N+1]` other than itself. -/
def divTest (N m : ℕ) : Bool := (range2 N).all fun i => decide (i = m) || decide (m % i ≠ 0)

lemma divTest_iff (N m : ℕ) (h2 : 2 ≤ m) (hN : m ≤ N + 1) : divTest N m = true ↔ m.Prime := by
  unfold divTest
  rw [List.all_eq_true]
  constructor
  · intro h
    rw [Nat.prime_def_minFac]
    refine ⟨h2, ?_⟩
    have hmf : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have h3 := hmf.two_le
    have h4 : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
    have := h (Nat.minFac m) ((mem_range2 _ _).2 ⟨h3, by omega⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq] at this
    rcases this with h5 | h5
    · exact h5
    · exact absurd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)) h5
  · intro hp i hi
    obtain ⟨hi2, _⟩ := (mem_range2 _ _).1 hi
    simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq]
    by_cases him : i = m
    · exact Or.inl him
    · right
      intro hmod
      have hd : i ∣ m := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd i hd with h | h
      · omega
      · exact him h

/-- The primes `≤ N + 1`, in increasing order. -/
def primesTo (N : ℕ) : List ℕ := (range2 N).filter fun m => divTest N m

lemma mem_primesTo (N x : ℕ) : x ∈ primesTo N ↔ x.Prime ∧ x ≤ N + 1 := by
  unfold primesTo
  rw [List.mem_filter, mem_range2]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(divTest_iff N x h1 h2).1 h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.two_le, h2⟩, (divTest_iff N x h1.two_le h2).2 h1⟩

lemma primesTo_nodup (N : ℕ) : (primesTo N).Nodup := (range2_nodup N).filter _

/-- Number of sieve primes `< p`. -/
def cntLt (N p : ℕ) : ℕ := ((primesTo N).filter fun q => decide (q < p)).length

lemma cntLt_eq (N p : ℕ) (hp : p ≤ N + 1) : cntLt N p = Nat.count Nat.Prime p := by
  unfold cntLt
  have hnd : ((primesTo N).filter fun q => decide (q < p)).Nodup := (primesTo_nodup N).filter _
  rw [← List.toFinset_card_of_nodup hnd, Nat.count_eq_card_filter_range]
  congr 1
  ext q
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_primesTo, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by omega⟩, h1⟩

/-- The `n`-th prime read off the sieve: the sieve prime with exactly `n` smaller sieve primes. -/
def primeAtIdx (N n : ℕ) : ℕ := selMin (primesTo N) fun p => decide (cntLt N p = n)

theorem primeAtIdx_eq (N n : ℕ) (hN : Nat.nth Nat.Prime n ≤ N + 1) :
    primeAtIdx N n = Nat.nth Nat.Prime n := by
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hx : Nat.nth Nat.Prime n ∈ primesTo N := (mem_primesTo _ _).2 ⟨Nat.prime_nth_prime n, hN⟩
  have hcnt : cntLt N (Nat.nth Nat.Prime n) = n := by
    rw [cntLt_eq _ _ hN]; exact Nat.count_nth_of_infinite hinf n
  refine selMin_eq (primesTo_nodup N) hx (by simpa using hcnt) ?_
  intro d hd hPd
  obtain ⟨hdp, hdN⟩ := (mem_primesTo _ _).1 hd
  have h1 : cntLt N d = n := by simpa using hPd
  rw [cntLt_eq _ _ hdN] at h1
  have := Nat.nth_count hdp
  rw [h1] at this
  exact this.le

/-- The primes of the variables `0, …, C-1`: the sieve primes with index in `[2C, 3C)`. -/
def varPrimes (N C : ℕ) : List ℕ :=
  (primesTo N).filter fun p => decide (2 * C ≤ cntLt N p) && decide (cntLt N p < 3 * C)

lemma varPrimes_nodup (N C : ℕ) : (varPrimes N C).Nodup := (primesTo_nodup N).filter _

theorem mem_varPrimes (N C : ℕ) (hN : Nat.nth Nat.Prime (3 * C) ≤ N + 1) (p : ℕ) :
    p ∈ varPrimes N C ↔ ∃ i, i < C ∧ p = pr C i := by
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  unfold varPrimes
  rw [List.mem_filter, mem_primesTo]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, hpN⟩, h1, h2⟩
    rw [cntLt_eq _ _ hpN] at h1 h2
    refine ⟨Nat.count Nat.Prime p - 2 * C, by omega, ?_⟩
    unfold pr
    have : 2 * C + (Nat.count Nat.Prime p - 2 * C) = Nat.count Nat.Prime p := by omega
    rw [this, Nat.nth_count hp]
  · rintro ⟨i, hi, rfl⟩
    have hle : pr C i ≤ Nat.nth Nat.Prime (3 * C) :=
      (Nat.nth_monotone hinf (by omega : 2 * C + i ≤ 3 * C))
    have hN' : pr C i ≤ N + 1 := hle.trans hN
    have hc : cntLt N (pr C i) = 2 * C + i := by
      rw [cntLt_eq _ _ hN']
      exact Nat.count_nth_of_infinite hinf _
    exact ⟨⟨pr_prime C i, hN'⟩, by omega, by omega⟩


lemma selMin_le {l : List ℕ} {P : ℕ → Bool} {B : ℕ} (hnd : l.Nodup) (hb : ∀ x ∈ l, x ≤ B) :
    selMin l P ≤ B := by
  by_cases hex : ∃ x ∈ l, P x = true
  · exact hb _ (selMin_spec hnd hex).1
  · unfold selMin
    have : (l.filter fun c => P c &&
        decide ((l.filter fun d => P d && decide (d < c)).length = 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc hh
      exact hex ⟨c, hc, (Bool.and_eq_true_iff.1 hh).1⟩
    rw [this]; simp

/-! ## 3. `PT` realisation of the sieve -/

section PTsieve
variable {α : Type} [Enc α]

theorem ptime_range2 {N : α → ℕ} (hN : PTime N) (hb : PolyBdd psize N) :
    PTime fun a => range2 (N a) :=
  ((PTime.list_map1 (PTime.id'.add' (PTime.const' 2))).comp' (PTime.list_range hN hb)).of_eq
    fun a => rfl

theorem ptime_divTest {N m : α → ℕ} (hN : PTime N) (hb : PolyBdd psize N) (hm : PTime m) :
    PTime fun a => divTest (N a) (m a) := by
  have hc : PTime fun z : α × ℕ => decide (z.2 = m z.1) || decide (m z.1 % z.2 ≠ 0) := by
    have h1 : PTime fun z : α × ℕ => decide (z.2 = m z.1) :=
      PTime.snd'.beq' (hm.comp' PTime.fst')
    have h2 : PTime fun z : α × ℕ => !decide (m z.1 % z.2 = 0) :=
      PTime.not' (((hm.comp' PTime.fst').mod' PTime.snd').beq' (PTime.const' 0))
    exact h1.or' (h2.of_eq fun z => by simp)
  exact (PTime.all' hc (ptime_range2 hN hb)).of_eq fun a => rfl

theorem ptime_primesTo {N : α → ℕ} (hN : PTime N) (hb : PolyBdd psize N) :
    PTime fun a => primesTo (N a) := by
  have hd : PTime fun z : α × ℕ => divTest (N z.1) z.2 :=
    ptime_divTest (N := fun z : α × ℕ => N z.1) (m := fun z : α × ℕ => z.2)
      (hN.comp' PTime.fst') (pb_fst hb) PTime.snd'
  exact ((PTime.list_filter hd).comp' (PTime.id'.pair' (ptime_range2 hN hb))).of_eq fun a => rfl

theorem ptime_cntLt {N p : α → ℕ} (hN : PTime N) (hb : PolyBdd psize N) (hp : PTime p) :
    PTime fun a => cntLt (N a) (p a) := by
  have hc : PTime fun z : α × ℕ => decide (z.2 < p z.1) :=
    (PTime.snd'.add' (PTime.const' 1)).ble' (hp.comp' PTime.fst')
  exact ((PTime.list_count hc).comp' (PTime.id'.pair' (ptime_primesTo hN hb))).of_eq fun a => rfl

theorem ptime_primeAtIdx {N n : α → ℕ} (hN : PTime N) (hb : PolyBdd psize N) (hn : PTime n) :
    PTime fun a => primeAtIdx (N a) (n a) := by
  have hP : PTime fun y : α × ℕ => decide (cntLt (N y.1) y.2 = n y.1) :=
    (ptime_cntLt (N := fun y : α × ℕ => N y.1) (p := fun y => y.2) (hN.comp' PTime.fst')
      (pb_fst hb) PTime.snd').beq' (hn.comp' PTime.fst')
  exact (ptime_selMin (ptime_primesTo hN hb) hP).of_eq fun a => rfl

theorem ptime_varPrimes {N C : α → ℕ} (hN : PTime N) (hb : PolyBdd psize N) (hC : PTime C) :
    PTime fun a => varPrimes (N a) (C a) := by
  have hcn : PTime fun y : α × ℕ => cntLt (N y.1) y.2 :=
    ptime_cntLt (N := fun y : α × ℕ => N y.1) (p := fun y => y.2) (hN.comp' PTime.fst')
      (pb_fst hb) PTime.snd'
  have hc : PTime fun y : α × ℕ =>
      decide (2 * C y.1 ≤ cntLt (N y.1) y.2) && decide (cntLt (N y.1) y.2 < 3 * C y.1) :=
    (((PTime.const' 2).mul' (hC.comp' PTime.fst')).ble' hcn).and'
      ((hcn.add' (PTime.const' 1)).ble' ((PTime.const' 3).mul' (hC.comp' PTime.fst')))
  exact ((PTime.list_filter hc).comp' (PTime.id'.pair' (ptime_primesTo hN hb))).of_eq fun a => rfl

end PTsieve

/-! ## 4. The parameters `M`, `h`, `B'` -/

/-- The sieve limit: `nth Prime (3C) ≤ Nlim C + 1`. -/
def Nlim (C : ℕ) : ℕ := 2 * (3 * C + 2) * (2 * Nat.size (3 * C + 1) + 1)

lemma nth_le_Nlim (C : ℕ) : Nat.nth Nat.Prime (3 * C) ≤ Nlim C + 1 :=
  le_trans (nth_prime_le (3 * C)) (Nat.le_add_right _ 1)

/-- The largest variable prime `pr C C = nth Prime (3C)`, read off the sieve. -/
def pmax (C : ℕ) : ℕ := primeAtIdx (Nlim C) (3 * C)

lemma pmax_eq (C : ℕ) : pmax C = pr C C := by
  unfold pmax pr
  rw [primeAtIdx_eq _ _ (nth_le_Nlim C), show 2 * C + C = 3 * C by ring]

/-- `M = 2^⌈log_2 max(128C, 2 p_max)⌉`. -/
def Mc (C : ℕ) : ℕ := 2 ^ nclog 2 (max (128 * C) (2 * pmax C))

lemma Mc_eq (C : ℕ) : Mc C = Mp C (pr C C) := by
  unfold Mc Mp
  rw [nclog_eq 2 _ (by norm_num), pmax_eq]

lemma Mc_pos (C : ℕ) : 1 ≤ Mc C := Nat.one_le_two_pow

def loC (C : ℕ) : ℕ := 4 * C * (2 * C + 1) * Mc C

/-- `h`: the least prime in `[lo, 2 lo]`. -/
def hcC (C : ℕ) : ℕ :=
  selMin ((List.range (loC C + 1)).map (· + loC C)) fun p => decide (2 ≤ p) && divTest (2 * loC C) p

lemma hcC_list_nodup (lo : ℕ) : ((List.range (lo + 1)).map (· + lo)).Nodup :=
  (List.nodup_range).map (fun a b h => by simpa using h)

lemma mem_hcC_list (lo x : ℕ) : x ∈ (List.range (lo + 1)).map (· + lo) ↔ lo ≤ x ∧ x ≤ 2 * lo := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - lo, by omega, by omega⟩

theorem hcC_eq (C : ℕ) (hC : 1 ≤ C) : hcC C = hp C (Mc C) := by
  have hM := Mc_pos C
  have hge := hp_ge C (Mc C)
  have hle := hp_le C (Mc C) hC hM
  have hlo : loC C = 4 * C * (2 * C + 1) * Mc C := rfl
  unfold hcC
  refine selMin_eq (hcC_list_nodup _) ?_ ?_ ?_
  · rw [mem_hcC_list]; omega
  · have hpr := hp_prime C (Mc C)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hpr.two_le, (divTest_iff _ _ hpr.two_le (by omega)).2 hpr⟩
  · intro d hd hPd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPd
    obtain ⟨hd2, hdt⟩ := hPd
    rw [mem_hcC_list] at hd
    have hdp := (divTest_iff _ _ hd2 (by omega)).1 hdt
    exact Nat.find_min' (exists_hp (4 * C * (2 * C + 1) * Mc C)) ⟨hdp, by omega⟩

/-- `B'` as a product of prime powers: `∏_{p ≤ 2C-1} p^{⌊log_p (2C-1)⌋}`. -/
def Bc (C : ℕ) : ℕ :=
  (((primesTo (2 * C)).filter fun p => decide (p ≤ 2 * C - 1)).map
    fun p => p ^ nlog p (2 * C - 1)).prod

lemma Bp_eq_prod (n : ℕ) :
    (Finset.Icc 1 n).lcm id = ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ Nat.log p n := by
  set S := (Finset.range (n + 1)).filter Nat.Prime with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hSle : ∀ p ∈ S, p ≤ n := fun p hp => by
    have := (Finset.mem_filter.1 hp).1
    rw [Finset.mem_range] at this; omega
  have hne : ∀ p ∈ S, p ^ Nat.log p n ≠ 0 := fun p hp => pow_ne_zero _ (hSp p hp).ne_zero
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hP0 : ∏ p ∈ S, p ^ Nat.log p n ≠ 0 := Finset.prod_ne_zero_iff.2 hne
    show i ∣ _
    rw [← Nat.factorization_le_iff_dvd (by omega) hP0]
    intro q
    rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
    have hsum : ∑ p ∈ S, ((p ^ Nat.log p n).factorization q) = if q ∈ S then Nat.log q n else 0 := by
      have : ∀ p ∈ S, (p ^ Nat.log p n).factorization q = if p = q then Nat.log p n else 0 := by
        intro p hp
        rw [(hSp p hp).factorization_pow, Finsupp.single_apply]
      rw [Finset.sum_congr rfl this]
      simp [Finset.sum_ite_eq']
    rw [hsum]
    by_cases hq : q ∈ S
    · rw [if_pos hq]
      have hqp := hSp q hq
      apply Nat.le_log_of_pow_le hqp.one_lt
      exact (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd i q)).trans hi.2
    · rw [if_neg hq]
      by_contra hpos
      have hqpr : q.Prime := by
        by_contra hnp
        exact hpos (by simp [Nat.factorization_eq_zero_of_not_prime _ hnp])
      have hqd : q ∣ i := Nat.dvd_of_factorization_pos (by omega)
      exact hq (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (by have := Nat.le_of_dvd (by omega) hqd; omega), hqpr⟩)
  · apply Finset.prod_dvd_of_isRelPrime
    · intro p hp p' hp' hne'
      exact Nat.coprime_iff_isRelPrime.1
        (Nat.Coprime.pow _ _ ((Nat.coprime_primes (hSp p hp) (hSp p' hp')).2 hne'))
    · intro p hp
      have hn0 : n ≠ 0 := by have := (hSp p hp).two_le; have := hSle p hp; omega
      refine Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨Nat.one_le_pow _ _ (hSp p hp).pos, ?_⟩)
      exact Nat.pow_log_le_self p hn0

theorem Bc_eq (C : ℕ) : Bc C = Bp C := by
  unfold Bc Bp
  rw [Bp_eq_prod]
  set L := (primesTo (2 * C)).filter fun p => decide (p ≤ 2 * C - 1) with hL
  have hnd : L.Nodup := (primesTo_nodup _).filter _
  have hfs : L.toFinset = (Finset.range (2 * C - 1 + 1)).filter Nat.Prime := by
    ext p
    simp only [hL, List.mem_toFinset, List.mem_filter, mem_primesTo, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by omega⟩, by omega⟩
  rw [← List.prod_toFinset _ hnd, hfs]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := (Finset.mem_filter.1 hp).2
  rw [nlog_eq p _ hpp.two_le]

def kc (C : ℕ) : ℕ := nclog 3 (Bc C)


/-! ## 5. Polynomial bounds and `PT` realisation of the parameters -/

section Params
variable {α : Type} [Enc α]

lemma pbn {F : ℕ → ℕ} (hF : PolyBdd (fun C : ℕ => C) F) {C : α → ℕ} (hb : PolyBdd psize C) :
    PolyBdd psize fun a => F (C a) := hF.comp hb

theorem ptime_max {f g : α → ℕ} (hf : PTime f) (hg : PTime g) :
    PTime fun a => max (f a) (g a) :=
  (PTime.ite' (hf.ble' hg) hg hf).of_eq fun a => by simp [max_def]

def bN (C : ℕ) : ℕ := 2 * (3 * C + 2) * (6 * C + 3)

lemma pb_bN : PolyBdd (fun C : ℕ => C) bN :=
  ((PolyBdd.const 2).mul (((PolyBdd.const 3).mul PolyBdd.self).add (PolyBdd.const 2))).mul
    (((PolyBdd.const 6).mul PolyBdd.self).add (PolyBdd.const 3))

lemma Nlim_le (C : ℕ) : Nlim C ≤ bN C := by
  unfold Nlim bN
  have := size_le_self (3 * C + 1)
  exact Nat.mul_le_mul_left _ (by omega)

lemma pmax_le (C : ℕ) : pmax C ≤ bN C + 1 :=
  selMin_le (primesTo_nodup _)
    (fun x hx => ((mem_primesTo _ _).1 hx).2.trans (Nat.add_le_add_right (Nlim_le C) 1))

def bM (C : ℕ) : ℕ := 256 * C + 4 * (bN C + 1)

lemma pb_bM : PolyBdd (fun C : ℕ => C) bM :=
  ((PolyBdd.const 256).mul PolyBdd.self).add ((PolyBdd.const 4).mul (pb_bN.add (PolyBdd.const 1)))

lemma Mc_le (C : ℕ) (hC : 1 ≤ C) : Mc C ≤ bM C := by
  have h1 : Mc C = Mp C (pmax C) := by
    unfold Mc Mp; rw [nclog_eq 2 _ (by norm_num)]
  rw [h1]
  have h2 := Mp_le C (pmax C) hC
  have h3 := pmax_le C
  unfold bM
  omega

def bLo (C : ℕ) : ℕ := 4 * C * (2 * C + 1) * bM C

lemma pb_bLo : PolyBdd (fun C : ℕ => C) bLo :=
  (((PolyBdd.const 4).mul PolyBdd.self).mul
    (((PolyBdd.const 2).mul PolyBdd.self).add (PolyBdd.const 1))).mul pb_bM

lemma loC_le (C : ℕ) (hC : 1 ≤ C) : loC C ≤ bLo C := by
  unfold loC bLo
  exact Nat.mul_le_mul_left _ (Mc_le C hC)

lemma hcC_le (C : ℕ) : hcC C ≤ 2 * loC C :=
  selMin_le (hcC_list_nodup _) (fun x hx => ((mem_hcC_list _ _).1 hx).2)

variable {C : α → ℕ} (hC : PTime C) (hb : PolyBdd psize C)
include hC hb

theorem ptime_Nlim : PTime fun a => Nlim (C a) :=
  (((PTime.const' 2).mul' (((PTime.const' 3).mul' hC).add' (PTime.const' 2))).mul'
    (((PTime.const' 2).mul' (PTime.nat_size.comp'
      (((PTime.const' 3).mul' hC).add' (PTime.const' 1)))).add' (PTime.const' 1))).of_eq
    fun a => rfl

theorem pb_Nlim : PolyBdd psize fun a => Nlim (C a) :=
  PolyBdd.of_le (fun a => Nlim_le _) (pbn pb_bN hb)

theorem ptime_pmax : PTime fun a => pmax (C a) :=
  (ptime_primeAtIdx (N := fun a => Nlim (C a)) (n := fun a => 3 * C a)
    (ptime_Nlim hC hb) (pb_Nlim hC hb) ((PTime.const' 3).mul' hC)).of_eq fun a => rfl

theorem ptime_Mc : PTime fun a => Mc (C a) := by
  have hmax : PTime fun a => max (128 * C a) (2 * pmax (C a)) :=
    ptime_max ((PTime.const' 128).mul' hC) ((PTime.const' 2).mul' (ptime_pmax hC hb))
  have hex : PTime fun a => nclog 2 (max (128 * C a) (2 * pmax (C a))) :=
    PTime.nclog (PTime.const' 2) hmax
  have hexb : PolyBdd psize fun a => nclog 2 (max (128 * C a) (2 * pmax (C a))) :=
    PolyBdd.of_le (fun a => nclog_le _ _) ((PTime.size_bdd hmax).add (PolyBdd.const 1))
  exact (PTime.nat_pow_bdd (PTime.const' 2) hex hexb).of_eq fun a => rfl

theorem pb_Mc (h1 : ∀ a, 1 ≤ C a) : PolyBdd psize fun a => Mc (C a) :=
  PolyBdd.of_le (fun a => Mc_le _ (h1 a)) (pbn pb_bM hb)

theorem ptime_loC : PTime fun a => loC (C a) :=
  ((((PTime.const' 4).mul' hC).mul' (((PTime.const' 2).mul' hC).add' (PTime.const' 1))).mul'
    (ptime_Mc hC hb)).of_eq fun a => rfl

theorem pb_loC (h1 : ∀ a, 1 ≤ C a) : PolyBdd psize fun a => loC (C a) :=
  PolyBdd.of_le (fun a => loC_le _ (h1 a)) (pbn pb_bLo hb)

theorem ptime_hcC (h1 : ∀ a, 1 ≤ C a) : PTime fun a => hcC (C a) := by
  have hlo := ptime_loC hC hb
  have hlob := pb_loC hC hb h1
  have hlist : PTime fun a => (List.range (loC (C a) + 1)).map (· + loC (C a)) :=
    PTime.map' (f := fun y : α × ℕ => y.2 + loC (C y.1))
      (l := fun a => List.range (loC (C a) + 1))
      (PTime.snd'.add' (hlo.comp' PTime.fst'))
      (PTime.list_range (n := fun a => loC (C a) + 1) (hlo.add' (PTime.const' 1))
        (hlob.add (PolyBdd.const 1)))
  have hP : PTime fun y : α × ℕ => decide (2 ≤ y.2) && divTest (2 * loC (C y.1)) y.2 :=
    ((PTime.const' 2).ble' PTime.snd').and'
      (ptime_divTest (N := fun y : α × ℕ => 2 * loC (C y.1)) (m := fun y => y.2)
        ((PTime.const' 2).mul' (hlo.comp' PTime.fst')) (pb_fst ((PolyBdd.const 2).mul hlob))
        PTime.snd')
  exact (ptime_selMin hlist hP).of_eq fun a => rfl

theorem pb_hcC (h1 : ∀ a, 1 ≤ C a) : PolyBdd psize fun a => hcC (C a) :=
  PolyBdd.of_le (fun a => (hcC_le _).trans (Nat.mul_le_mul_left 2 (loC_le _ (h1 a))))
    ((PolyBdd.const 2).mul (pbn pb_bLo hb))

theorem ptime_Bc : PTime fun a => Bc (C a) := by
  have hN : PTime fun a => 2 * C a := (PTime.const' 2).mul' hC
  have hNb : PolyBdd psize fun a => 2 * C a := (PolyBdd.const 2).mul hb
  have hn1 : PTime fun a => 2 * C a - 1 := hN.sub' (PTime.const' 1)
  have hL : PTime fun a => (primesTo (2 * C a)).filter fun p => decide (p ≤ 2 * C a - 1) := by
    have hc : PTime fun z : α × ℕ => decide (z.2 ≤ 2 * C z.1 - 1) :=
      PTime.snd'.ble' (hn1.comp' PTime.fst')
    exact (PTime.list_filter hc).comp' (PTime.id'.pair' (ptime_primesTo hN hNb))
  have hf : PTime fun y : α × ℕ => y.2 ^ nlog y.2 (2 * C y.1 - 1) := by
    have hex : PTime fun y : α × ℕ => nlog y.2 (2 * C y.1 - 1) :=
      PTime.nlog PTime.snd' (hn1.comp' PTime.fst')
    have hexb : PolyBdd psize fun y : α × ℕ => nlog y.2 (2 * C y.1 - 1) :=
      PolyBdd.of_le (fun y => nlog_le _ _) (PTime.size_bdd (hn1.comp' PTime.fst'))
    exact PTime.nat_pow_bdd PTime.snd' hex hexb
  exact (PTime.list_prod.comp' (PTime.map' hf hL)).of_eq fun a => rfl

theorem ptime_kc : PTime fun a => kc (C a) :=
  (PTime.nclog (PTime.const' 3) (ptime_Bc hC hb)).of_eq fun a => rfl

theorem pb_kc : PolyBdd psize fun a => kc (C a) :=
  PolyBdd.of_le (fun a => nclog_le _ _) ((PTime.size_bdd (ptime_Bc hC hb)).add (PolyBdd.const 1))

end Params

/-! ## 6. The integer `c_{r,q}` as a bounded search -/

/-- `c_{r,q}`: the least `c < h q` with `c ≥ 1`, `c ≡ 1 (h)`, `c r ≡ 1 (q)`, searched in `[0, R)`. -/
def cfunC (R h r q : ℕ) : ℕ :=
  selMin (List.range R) fun c =>
    decide (c < h * q) && decide (1 ≤ c) && decide (c % h = 1) && decide ((c * r) % q = 1 % q)

lemma cfun_uniq (h q r c d : ℕ) (hhq : Nat.Coprime h q) (hrq : Nat.Coprime r q)
    (hc : c < h * q) (hd : d < h * q) (hc1 : c % h = 1) (hd1 : d % h = 1)
    (hcr : (c * r) % q = 1 % q) (hdr : (d * r) % q = 1 % q) : c = d := by
  have h1 : c ≡ d [MOD h] := by unfold Nat.ModEq; omega
  have h2 : c * r ≡ d * r [MOD q] := by unfold Nat.ModEq; omega
  have h3 : c ≡ d [MOD q] := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hrq) h2
  exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul hhq).1 ⟨h1, h3⟩) hc hd

theorem cfunC_eq (R h r r' q : ℕ) (hR : h * q ≤ R) (hh : 1 < h) (hq : 0 < q)
    (hhq : Nat.Coprime h q) (hrq : Nat.Coprime r q) (hrr : r' % q = r % q) :
    cfunC R h r' q = cfun h (r : ℤ) q := by
  obtain ⟨c1, c2, c3, c4⟩ := cfun_spec h (r : ℤ) q hh hq hhq (Nat.isCoprime_iff_coprime.2 hrq)
  have hc4 : (cfun h (r : ℤ) q * r) % q = 1 % q := by
    have : ((cfun h (r : ℤ) q * r : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD q] := by exact_mod_cast c4
    exact Int.natCast_modEq_iff.1 this
  unfold cfunC
  refine selMin_eq List.nodup_range (List.mem_range.2 (by omega)) ?_ ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨c2, c1⟩, c3⟩, ?_⟩
    have : (cfun h (r : ℤ) q * r') % q = (cfun h (r : ℤ) q * r) % q := by
      have : r' ≡ r [MOD q] := hrr
      exact (Nat.ModEq.mul_left _ this)
    rw [this, hc4]
  · intro d hd hPd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPd
    obtain ⟨⟨⟨hd1, _⟩, hd3⟩, hd4⟩ := hPd
    have hd4' : (d * r) % q = 1 % q := by
      have : d * r' ≡ d * r [MOD q] := Nat.ModEq.mul_left _ hrr
      have h5 : (d * r') % q = (d * r) % q := this
      rw [← h5]; exact hd4
    exact (cfun_uniq h q r _ d hhq hrq c2 hd1 c3 hd3 hc4 hd4').le

section PTcfun
variable {α : Type} [Enc α]

theorem ptime_cfunC {R h r q : α → ℕ} (hR : PTime R) (hRb : PolyBdd psize R) (hh : PTime h)
    (hr : PTime r) (hq : PTime q) : PTime fun a => cfunC (R a) (h a) (r a) (q a) := by
  have hP : PTime fun y : α × ℕ =>
      decide (y.2 < h y.1 * q y.1) && decide (1 ≤ y.2) && decide (y.2 % h y.1 = 1) &&
        decide ((y.2 * r y.1) % q y.1 = 1 % q y.1) := by
    have p1 : PTime fun y : α × ℕ => decide (y.2 < h y.1 * q y.1) :=
      (PTime.snd'.add' (PTime.const' 1)).ble' ((hh.comp' PTime.fst').mul' (hq.comp' PTime.fst'))
    have p2 : PTime fun y : α × ℕ => decide (1 ≤ y.2) := (PTime.const' 1).ble' PTime.snd'
    have p3 : PTime fun y : α × ℕ => decide (y.2 % h y.1 = 1) :=
      (PTime.snd'.mod' (hh.comp' PTime.fst')).beq' (PTime.const' 1)
    have p4 : PTime fun y : α × ℕ => decide ((y.2 * r y.1) % q y.1 = 1 % q y.1) :=
      ((PTime.snd'.mul' (hr.comp' PTime.fst')).mod' (hq.comp' PTime.fst')).beq'
        ((PTime.const' 1).mod' (hq.comp' PTime.fst'))
    exact ((p1.and' p2).and' p3).and' p4
  exact (ptime_selMin (PTime.list_range hR hRb) hP).of_eq fun a => rfl

end PTcfun

#print axioms Bc_eq
#print axioms hcC_eq
#print axioms primeAtIdx_eq
#print axioms mem_varPrimes
#print axioms ptime_primeAtIdx
#print axioms ptime_hcC
#print axioms ptime_Bc
#print axioms cfunC_eq
#print axioms ptime_cfunC

end LonelyCxGap
