/-
# The offsets of the exponent-1/3 gap construction as an exact integer test (Stage Z3, part 2)

Imports Mathlib, `CxGap3` (hence `CxGap2`, `CxGap`, ... and `LonelyNP*`).

IMPORTANT STATUS NOTE.  `PT` is a *stand-in for polynomial time* (see `CxCore.lean`).  Every
`PTime` statement below is a statement in that stand-in algebra; soundness on Turing machines is
not formalised.

What this file does, in plain terms.  For one clause with modulus `q` (the product of the primes
of its variables) and residue `r`, an *offset* is a number `j` with `1 ≤ j < q` such that, for all
integers `x` of the allowed residue pattern with `x ≢ r (q)`, all layers `1 ≤ z ≤ 2C` and all `u`
with `u ≡ 1 (h)`, `u r ≡ x (q)`, the point `z j u / (h q)` is at distance `≥ 1/M` from the integers
(`ClauseOff` of `LonelyNPGap2`).  This module

* proves `dist_ge_iff`: for an integer `n`, `1/M ≤ dist1 (n/N)` iff `N ≤ M * min w (N - w)` with
  `w = n mod N` (an integer test);
* defines `offTest`, a Boolean test that ranges over *residues* only (`x < q`, `u < h q`,
  `z ≤ 2C`), and proves `offProp_iff`: it holds iff the real-number offset property holds
  (the reduction of `x`, `u` modulo `q`, `h q`);
* shows `offTest` is a `PT` function of its parameters (`ptime_offTest`) and that the least
  offset can be found by a bounded search (`jjSel`, `ptime_jjSel`, `jjSel_eq`).
-/
import Mathlib
import LRSpectrumFull.CxGap3

namespace LonelyCxGap

open LonelyCx LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. The distance test -/

section Dist

lemma toNat_emod_cast (n : ℤ) (N : ℕ) (hN : 0 < N) :
    (((n % (N : ℤ)).toNat : ℕ) : ℤ) = n % (N : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN.ne'))

lemma toNat_emod_lt (n : ℤ) (N : ℕ) (hN : 0 < N) : (n % (N : ℤ)).toNat < N := by
  have h1 := toNat_emod_cast n N hN
  have h2 := Int.emod_lt_of_pos n (by exact_mod_cast hN : (0 : ℤ) < N)
  omega

lemma toNat_emod_nat (u N : ℕ) (hu : u < N) : (((u : ℤ)) % (N : ℤ)).toNat = u := by
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hu)]
  simp

theorem dist_ge_iff (n : ℤ) (N M : ℕ) (hN : 0 < N) (hM : 0 < M) :
    1 / (M : ℝ) ≤ dist1 ((n : ℝ) / (N : ℝ)) ↔
      N ≤ M * min (n % (N : ℤ)).toNat (N - (n % (N : ℤ)).toNat) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hw0 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
  have hwN := toNat_emod_lt n N hN
  have hwc : (((n % (N : ℤ)) : ℤ) : ℝ) = (((n % (N : ℤ)).toNat : ℕ) : ℝ) := by
    exact_mod_cast (toNat_emod_cast n N hN).symm
  have hf : Int.fract ((n : ℝ) / N) = (((n % (N : ℤ)).toNat : ℕ) : ℝ) / N := by
    rw [Int.fract_div_intCast_eq_div_intCast_mod, hwc]
  rw [dist1_eq_min, hf]
  set w := (n % (N : ℤ)).toNat with hw
  have h1 : 1 - (w : ℝ) / N = ((N - w : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub hwN.le]; field_simp
  rw [h1]
  have h2 : min ((w : ℝ) / N) (((N - w : ℕ) : ℝ) / N) = ((min w (N - w) : ℕ) : ℝ) / N := by
    rw [Nat.cast_min, min_div_div_right hNr.le]
  rw [h2, div_le_div_iff₀ hMr hNr]
  constructor
  · intro h
    have : (N : ℝ) ≤ M * ((min w (N - w) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · intro h
    have : (N : ℝ) ≤ M * ((min w (N - w) : ℕ) : ℝ) := by exact_mod_cast h
    linarith

end Dist

/-! ## 2. Reduction of residues -/

section Residues

lemma pat_iff (x : ℤ) (p q : ℕ) (hp : 2 < p) (hpq : p ∣ q) (hq : 0 < q) (e : ℕ) (he : e < p) :
    x ≡ (e : ℤ) [ZMOD p] ↔ (x % (q : ℤ)).toNat % p = e := by
  have hx0 := toNat_emod_cast x q hq
  have key : (((x % (q : ℤ)).toNat % p : ℕ) : ℤ) = x % (p : ℤ) := by
    rw [Int.natCast_mod, hx0]; exact Int.emod_emod_of_dvd x (by exact_mod_cast hpq)
  have he' : (e : ℤ) % (p : ℤ) = e := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast he)
  unfold Int.ModEq
  rw [he', ← key]
  constructor <;> intro h <;> exact_mod_cast h

lemma res_iff (x : ℤ) (q r r' : ℕ) (hq : 0 < q) (hr' : r' < q) (hrr : r' % q = r % q) :
    x ≡ (r : ℤ) [ZMOD q] ↔ (x % (q : ℤ)).toNat = r' := by
  have hx0 := toNat_emod_cast x q hq
  have hr : (r : ℤ) % (q : ℤ) = r' := by
    rw [← Int.natCast_mod, ← hrr, Nat.mod_eq_of_lt hr']
  unfold Int.ModEq
  rw [hr, ← hx0]
  constructor <;> intro h <;> exact_mod_cast h

lemma u_h_iff (u : ℤ) (h q : ℕ) (hh : 1 < h) (hq : 0 < q) :
    u ≡ 1 [ZMOD h] ↔ (u % ((h * q : ℕ) : ℤ)).toNat % h = 1 := by
  have hN : 0 < h * q := Nat.mul_pos (by omega) hq
  have hu0 := toNat_emod_cast u (h * q) hN
  have key : (((u % ((h * q : ℕ) : ℤ)).toNat % h : ℕ) : ℤ) = u % (h : ℤ) := by
    rw [Int.natCast_mod, hu0]
    exact Int.emod_emod_of_dvd u (by exact_mod_cast Dvd.intro q rfl)
  have h1 : (1 : ℤ) % (h : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hh)
  unfold Int.ModEq
  rw [h1, ← key]
  constructor <;> intro h <;> exact_mod_cast h

lemma u_r_iff (u x : ℤ) (h q r r' : ℕ) (hh : 1 < h) (hq : 0 < q) (hr' : r' < q)
    (hrr : r' % q = r % q) :
    u * (r : ℤ) ≡ x [ZMOD q] ↔
      ((u % ((h * q : ℕ) : ℤ)).toNat * r') % q = (x % (q : ℤ)).toNat := by
  have hN : 0 < h * q := Nat.mul_pos (by omega) hq
  have hu0 := toNat_emod_cast u (h * q) hN
  have hx0 := toNat_emod_cast x q hq
  have hrz : (r' : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) := by
    rw [← Int.natCast_mod, ← Int.natCast_mod, hrr]
  have key : ((((u % ((h * q : ℕ) : ℤ)).toNat * r') % q : ℕ) : ℤ) = (u * (r : ℤ)) % (q : ℤ) := by
    rw [Int.natCast_mod, Nat.cast_mul, hu0, Int.mul_emod, Int.emod_emod_of_dvd u (by exact_mod_cast Dvd.intro_left h rfl), hrz,
      ← Int.mul_emod]
  unfold Int.ModEq
  rw [← key, ← hx0]
  constructor <;> intro h <;> exact_mod_cast h

lemma wnat (z j : ℕ) (u : ℤ) (N : ℕ) (hN : 0 < N) :
    ((((z : ℤ) * j * u) % (N : ℤ)).toNat) = (z * j * (u % (N : ℤ)).toNat) % N := by
  apply Nat.cast_injective (R := ℤ)
  rw [toNat_emod_cast _ _ hN, Int.natCast_mod]
  push_cast
  rw [toNat_emod_cast u N hN, Int.mul_emod, Int.mul_emod ((z : ℤ) * j) (u % (N : ℤ)),
    Int.emod_emod]

end Residues

/-! ## 3. The integer offset test -/

/-- one layer: `N ≤ M · min(w, N - w)` with `w = (z0+1) j u mod N`. -/
def zBody (M N j u z0 : ℕ) : Bool :=
  decide (N ≤ M * min (((z0 + 1) * j * u) % N) (N - ((z0 + 1) * j * u) % N))

/-- all layers `1 ≤ z ≤ 2C`. -/
def zAll (C M N j u : ℕ) : Bool := (List.range (2 * C)).all fun z0 => zBody M N j u z0

/-- the admissible `u`: `u < h q`, `u ≡ 1 (h)`, `u r ≡ x (q)`. -/
def condU (h q r x u : ℕ) : Bool :=
  decide (u < h * q) && decide (u % h = 1) && decide ((u * r) % q = x)

def uAll (C M h q r Rh j x : ℕ) : Bool :=
  ((List.range Rh).filter fun u => condU h q r x u).all fun u => zAll C M (h * q) j u

/-- the admissible `x`: `x < q`, residue `1` or `2` modulo every prime of the clause, `x ≠ r`. -/
def condX (q r x : ℕ) (ps : List ℕ) : Bool :=
  decide (x < q) && ps.all (fun p => decide (x % p = 1) || decide (x % p = 2)) && decide (x ≠ r)

/-- **The offset test** for the offset `j`. -/
def offTest (C M h q r Qm Rh : ℕ) (ps : List ℕ) (j : ℕ) : Bool :=
  ((List.range Qm).filter fun x => condX q r x ps).all fun x => uAll C M h q r Rh j x

/-- The unfolded form of `offTest`. -/
def offProp (C M h q r Qm Rh : ℕ) (ps : List ℕ) (j : ℕ) : Prop :=
  ∀ x, x < Qm → x < q → (∀ p ∈ ps, x % p = 1 ∨ x % p = 2) → x ≠ r →
    ∀ u, u < Rh → u < h * q → u % h = 1 → (u * r) % q = x →
      ∀ z0, z0 < 2 * C →
        h * q ≤ M * min (((z0 + 1) * j * u) % (h * q)) (h * q - ((z0 + 1) * j * u) % (h * q))

theorem offTest_iff (C M h q r Qm Rh : ℕ) (ps : List ℕ) (j : ℕ) :
    offTest C M h q r Qm Rh ps j = true ↔ offProp C M h q r Qm Rh ps j := by
  unfold offTest uAll zAll zBody condU condX offProp
  simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro H x hxQ hxq hpat hxr u huR huhq huh hur z0 hz
    exact H x ⟨hxQ, ⟨hxq, hpat⟩, hxr⟩ u ⟨huR, ⟨huhq, huh⟩, hur⟩ z0 hz
  · rintro H x ⟨hxQ, ⟨hxq, hpat⟩, hxr⟩ u ⟨huR, ⟨huhq, huh⟩, hur⟩ z0 hz
    exact H x hxQ hxq hpat hxr u huR huhq huh hur z0 hz

/-- The real-number offset property of a clause (the `j`-part of `ClauseOff`, with the pattern
only on the primes `Pq` of the clause). -/
def PoffR (C M h q r : ℕ) (Pq : Finset ℕ) (j : ℕ) : Prop :=
  ∀ x : ℤ, (∀ p ∈ Pq, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) → ¬ x ≡ (r : ℤ) [ZMOD q] →
    ∀ z : ℕ, 1 ≤ z → z ≤ 2 * C → ∀ u : ℤ, u ≡ 1 [ZMOD h] → u * (r : ℤ) ≡ x [ZMOD q] →
      1 / (M : ℝ) ≤ dist1 (((z : ℤ) * j * u : ℤ) / ((h * q : ℕ) : ℝ))

/-- **The integer test is exactly the real offset property** (for the residue `r' = r mod q`). -/
theorem offProp_iff (C M h q r r' Qm Rh : ℕ) (ps : List ℕ) (Pq : Finset ℕ) (j : ℕ)
    (hh : 1 < h) (hq : 0 < q) (hM : 0 < M) (hqQ : q ≤ Qm) (hhqR : h * q ≤ Rh)
    (hr' : r' < q) (hrr : r' % q = r % q) (hps : ps.toFinset = Pq)
    (hp3 : ∀ p ∈ Pq, 2 < p) (hpq : ∀ p ∈ Pq, p ∣ q) :
    offProp C M h q r' Qm Rh ps j ↔ PoffR C M h q r Pq j := by
  have hN : 0 < h * q := Nat.mul_pos (by omega) hq
  have hmem : ∀ p ∈ ps, p ∈ Pq := fun p hp => by rw [← hps]; exact List.mem_toFinset.2 hp
  have hmem' : ∀ p ∈ Pq, p ∈ ps := fun p hp => by rw [← hps] at hp; exact List.mem_toFinset.1 hp
  unfold offProp PoffR
  constructor
  · intro H x hpat hxr z hz1 hz2 u hu1 hu2
    have hx0 : (x % (q : ℤ)).toNat < q := toNat_emod_lt x q hq
    have hu0 : (u % ((h * q : ℕ) : ℤ)).toNat < h * q := toNat_emod_lt u (h * q) hN
    have hxr' : (x % (q : ℤ)).toNat ≠ r' := fun he => hxr ((res_iff x q r r' hq hr' hrr).2 he)
    have hpat' : ∀ p ∈ ps, (x % (q : ℤ)).toNat % p = 1 ∨ (x % (q : ℤ)).toNat % p = 2 := by
      intro p hp
      have hpP := hmem p hp
      have h2 := hp3 p hpP
      rcases hpat p hpP with h1 | h1
      · left
        exact (pat_iff x p q h2 (hpq p hpP) hq 1 (by omega)).1 (by exact_mod_cast h1)
      · right
        exact (pat_iff x p q h2 (hpq p hpP) hq 2 (by omega)).1 (by exact_mod_cast h1)
    have hu1' := (u_h_iff u h q hh hq).1 hu1
    have hu2' := (u_r_iff u x h q r r' hh hq hr' hrr).1 hu2
    have key := H _ (hx0.trans_le hqQ) hx0 hpat' hxr' _ (hu0.trans_le hhqR) hu0 hu1' hu2' (z - 1)
      (by omega)
    have hz' : z - 1 + 1 = z := by omega
    rw [hz'] at key
    rw [dist_ge_iff _ (h * q) M hN hM, wnat z j u (h * q) hN]
    exact key
  · intro H x hxQ hxq hpat hxr u huR huhq huh hur z0 hz0
    have hxz : ((x : ℤ) % (q : ℤ)).toNat = x := toNat_emod_nat x q hxq
    have huz : ((u : ℤ) % ((h * q : ℕ) : ℤ)).toNat = u := toNat_emod_nat u (h * q) huhq
    have key := H (x : ℤ) (fun p hp => by
        have h2 := hp3 p hp
        rcases hpat p (hmem' p hp) with h1 | h1
        · left
          have := (pat_iff (x : ℤ) p q h2 (hpq p hp) hq 1 (by omega)).2 (by rw [hxz]; exact h1)
          exact_mod_cast this
        · right
          have := (pat_iff (x : ℤ) p q h2 (hpq p hp) hq 2 (by omega)).2 (by rw [hxz]; exact h1)
          exact_mod_cast this)
      (fun hc => hxr (by rw [← hxz]; exact (res_iff (x : ℤ) q r r' hq hr' hrr).1 hc))
      (z0 + 1) (by omega) (by omega) (u : ℤ)
      ((u_h_iff (u : ℤ) h q hh hq).2 (by rw [huz]; exact huh))
      ((u_r_iff (u : ℤ) (x : ℤ) h q r r' hh hq hr' hrr).2 (by rw [huz, hxz]; exact hur))
    rw [dist_ge_iff _ (h * q) M hN hM, wnat (z0 + 1) j (u : ℤ) (h * q) hN, huz] at key
    exact key

/-! ## 4. `PT` realisation -/

section PToff
variable {α : Type} [Enc α]

theorem ptime_min {f g : α → ℕ} (hf : PTime f) (hg : PTime g) :
    PTime fun a => min (f a) (g a) :=
  (PTime.ite' (hf.ble' hg) hf hg).of_eq fun a => by simp [min_def]

theorem ptime_zBody {M N j u z0 : α → ℕ} (hM : PTime M) (hN : PTime N) (hj : PTime j)
    (hu : PTime u) (hz : PTime z0) :
    PTime fun a => zBody (M a) (N a) (j a) (u a) (z0 a) := by
  have hw : PTime fun a => ((z0 a + 1) * j a * u a) % N a :=
    ((((hz.add' (PTime.const' 1)).mul' hj).mul' hu).mod' hN)
  exact (hN.ble' (hM.mul' (ptime_min hw (hN.sub' hw)))).of_eq fun a => rfl

theorem ptime_zAll {C M N j u : α → ℕ} (hC : PTime C) (hCb : PolyBdd psize C) (hM : PTime M)
    (hN : PTime N) (hj : PTime j) (hu : PTime u) :
    PTime fun a => zAll (C a) (M a) (N a) (j a) (u a) := by
  have hz : PTime fun y : α × ℕ => zBody (M y.1) (N y.1) (j y.1) (u y.1) y.2 :=
    ptime_zBody (M := fun y : α × ℕ => M y.1) (N := fun y : α × ℕ => N y.1)
      (j := fun y : α × ℕ => j y.1) (u := fun y : α × ℕ => u y.1) (z0 := fun y => y.2)
      (hM.comp' PTime.fst') (hN.comp' PTime.fst') (hj.comp' PTime.fst') (hu.comp' PTime.fst')
      PTime.snd'
  exact (PTime.all' hz (PTime.list_range ((PTime.const' 2).mul' hC)
    ((PolyBdd.const 2).mul hCb))).of_eq fun a => rfl

theorem ptime_condU {h q r x u : α → ℕ} (hh : PTime h) (hq : PTime q) (hr : PTime r)
    (hx : PTime x) (hu : PTime u) :
    PTime fun a => condU (h a) (q a) (r a) (x a) (u a) := by
  have p1 : PTime fun a => decide (u a < h a * q a) :=
    (hu.add' (PTime.const' 1)).ble' (hh.mul' hq)
  have p2 : PTime fun a => decide (u a % h a = 1) := (hu.mod' hh).beq' (PTime.const' 1)
  have p3 : PTime fun a => decide ((u a * r a) % q a = x a) := ((hu.mul' hr).mod' hq).beq' hx
  exact ((p1.and' p2).and' p3).of_eq fun a => rfl

theorem ptime_uAll {C M h q r Rh j x : α → ℕ} (hC : PTime C) (hCb : PolyBdd psize C)
    (hM : PTime M) (hh : PTime h) (hq : PTime q) (hr : PTime r) (hRh : PTime Rh)
    (hRb : PolyBdd psize Rh) (hj : PTime j) (hx : PTime x) :
    PTime fun a => uAll (C a) (M a) (h a) (q a) (r a) (Rh a) (j a) (x a) := by
  have hcond : PTime fun y : α × ℕ => condU (h y.1) (q y.1) (r y.1) (x y.1) y.2 :=
    ptime_condU (h := fun y : α × ℕ => h y.1) (q := fun y : α × ℕ => q y.1)
      (r := fun y : α × ℕ => r y.1) (x := fun y : α × ℕ => x y.1) (u := fun y => y.2)
      (hh.comp' PTime.fst') (hq.comp' PTime.fst') (hr.comp' PTime.fst') (hx.comp' PTime.fst')
      PTime.snd'
  have hlist : PTime fun a => (List.range (Rh a)).filter fun u => condU (h a) (q a) (r a) (x a) u :=
    (PTime.list_filter hcond).comp' (PTime.id'.pair' (PTime.list_range hRh hRb))
  have hz : PTime fun y : α × ℕ =>
      zAll (C y.1) (M y.1) (h y.1 * q y.1) (j y.1) y.2 :=
    ptime_zAll (C := fun y : α × ℕ => C y.1) (M := fun y : α × ℕ => M y.1)
      (N := fun y : α × ℕ => h y.1 * q y.1) (j := fun y : α × ℕ => j y.1) (u := fun y => y.2)
      (hC.comp' PTime.fst') (pb_fst hCb) (hM.comp' PTime.fst')
      ((hh.comp' PTime.fst').mul' (hq.comp' PTime.fst')) (hj.comp' PTime.fst') PTime.snd'
  exact (PTime.all' hz hlist).of_eq fun a => rfl

theorem ptime_condX {q r : α → ℕ} {ps : α → List ℕ} {x : α → ℕ} (hq : PTime q) (hr : PTime r)
    (hps : PTime ps) (hx : PTime x) :
    PTime fun a => condX (q a) (r a) (x a) (ps a) := by
  have p1 : PTime fun a => decide (x a < q a) := (hx.add' (PTime.const' 1)).ble' hq
  have p2 : PTime fun a => (ps a).all fun p => decide (x a % p = 1) || decide (x a % p = 2) := by
    have hc : PTime fun y : α × ℕ => decide (x y.1 % y.2 = 1) || decide (x y.1 % y.2 = 2) :=
      (((hx.comp' PTime.fst').mod' PTime.snd').beq' (PTime.const' 1)).or'
        (((hx.comp' PTime.fst').mod' PTime.snd').beq' (PTime.const' 2))
    exact PTime.all' hc hps
  have p3 : PTime fun a => decide (x a ≠ r a) :=
    (PTime.not' ((hx.beq' hr))).of_eq fun a => by simp
  exact ((p1.and' p2).and' p3).of_eq fun a => rfl

theorem ptime_offTest {C M h q r Qm Rh j : α → ℕ} {ps : α → List ℕ} (hC : PTime C)
    (hCb : PolyBdd psize C) (hM : PTime M) (hh : PTime h) (hq : PTime q) (hr : PTime r)
    (hQm : PTime Qm) (hQb : PolyBdd psize Qm) (hRh : PTime Rh) (hRb : PolyBdd psize Rh)
    (hps : PTime ps) (hj : PTime j) :
    PTime fun a => offTest (C a) (M a) (h a) (q a) (r a) (Qm a) (Rh a) (ps a) (j a) := by
  have hcond : PTime fun y : α × ℕ => condX (q y.1) (r y.1) y.2 (ps y.1) :=
    ptime_condX (q := fun y : α × ℕ => q y.1) (r := fun y : α × ℕ => r y.1)
      (ps := fun y : α × ℕ => ps y.1) (x := fun y => y.2) (hq.comp' PTime.fst')
      (hr.comp' PTime.fst') (hps.comp' PTime.fst') PTime.snd'
  have hlist : PTime fun a => (List.range (Qm a)).filter fun x => condX (q a) (r a) x (ps a) :=
    (PTime.list_filter hcond).comp' (PTime.id'.pair' (PTime.list_range hQm hQb))
  have hu : PTime fun y : α × ℕ =>
      uAll (C y.1) (M y.1) (h y.1) (q y.1) (r y.1) (Rh y.1) (j y.1) y.2 :=
    ptime_uAll (C := fun y : α × ℕ => C y.1) (M := fun y : α × ℕ => M y.1)
      (h := fun y : α × ℕ => h y.1) (q := fun y : α × ℕ => q y.1) (r := fun y : α × ℕ => r y.1)
      (Rh := fun y : α × ℕ => Rh y.1) (j := fun y : α × ℕ => j y.1) (x := fun y => y.2)
      (hC.comp' PTime.fst') (pb_fst hCb) (hM.comp' PTime.fst') (hh.comp' PTime.fst')
      (hq.comp' PTime.fst') (hr.comp' PTime.fst') (hRh.comp' PTime.fst') (pb_fst hRb)
      (hj.comp' PTime.fst') PTime.snd'
  exact (PTime.all' hu hlist).of_eq fun a => rfl

end PToff

/-! ## 5. The least offset as a bounded search -/

/-- The least `j ∈ [1, q)` passing the integer test, searched in `[0, Qm)`. -/
def jjSel (C M h q r Qm Rh : ℕ) (ps : List ℕ) : ℕ :=
  selMin (List.range Qm) fun j =>
    decide (1 ≤ j) && decide (j < q) && offTest C M h q r Qm Rh ps j

section PTjj
variable {α : Type} [Enc α]

theorem ptime_jjSel {C M h q r Qm Rh : α → ℕ} {ps : α → List ℕ} (hC : PTime C)
    (hCb : PolyBdd psize C) (hM : PTime M) (hh : PTime h) (hq : PTime q) (hr : PTime r)
    (hQm : PTime Qm) (hQb : PolyBdd psize Qm) (hRh : PTime Rh) (hRb : PolyBdd psize Rh)
    (hps : PTime ps) :
    PTime fun a => jjSel (C a) (M a) (h a) (q a) (r a) (Qm a) (Rh a) (ps a) := by
  have hP : PTime fun y : α × ℕ => decide (1 ≤ y.2) && decide (y.2 < q y.1) &&
      offTest (C y.1) (M y.1) (h y.1) (q y.1) (r y.1) (Qm y.1) (Rh y.1) (ps y.1) y.2 := by
    have p1 : PTime fun y : α × ℕ => decide (1 ≤ y.2) := (PTime.const' 1).ble' PTime.snd'
    have p2 : PTime fun y : α × ℕ => decide (y.2 < q y.1) :=
      (PTime.snd'.add' (PTime.const' 1)).ble' (hq.comp' PTime.fst')
    have p3 : PTime fun y : α × ℕ =>
        offTest (C y.1) (M y.1) (h y.1) (q y.1) (r y.1) (Qm y.1) (Rh y.1) (ps y.1) y.2 :=
      ptime_offTest (C := fun y : α × ℕ => C y.1) (M := fun y : α × ℕ => M y.1)
        (h := fun y : α × ℕ => h y.1) (q := fun y : α × ℕ => q y.1) (r := fun y : α × ℕ => r y.1)
        (Qm := fun y : α × ℕ => Qm y.1) (Rh := fun y : α × ℕ => Rh y.1)
        (ps := fun y : α × ℕ => ps y.1) (j := fun y => y.2)
        (hC.comp' PTime.fst') (pb_fst hCb) (hM.comp' PTime.fst') (hh.comp' PTime.fst')
        (hq.comp' PTime.fst') (hr.comp' PTime.fst') (hQm.comp' PTime.fst') (pb_fst hQb)
        (hRh.comp' PTime.fst') (pb_fst hRb) (hps.comp' PTime.fst') PTime.snd'
    exact (p1.and' p2).and' p3
  exact (ptime_selMin (PTime.list_range hQm hQb) hP).of_eq fun a => rfl

end PTjj

/-- **The search finds the least semantic offset.**  If `j0` is the least `j ∈ [1, q)` with the
real offset property, `jjSel` returns `j0`. -/
theorem jjSel_eq (C M h q r r' Qm Rh : ℕ) (ps : List ℕ) (Pq : Finset ℕ) (j0 : ℕ)
    (hh : 1 < h) (hq : 0 < q) (hM : 0 < M) (hqQ : q ≤ Qm) (hhqR : h * q ≤ Rh)
    (hr' : r' < q) (hrr : r' % q = r % q) (hps : ps.toFinset = Pq)
    (hp3 : ∀ p ∈ Pq, 2 < p) (hpq : ∀ p ∈ Pq, p ∣ q)
    (hj1 : 1 ≤ j0) (hjq : j0 < q) (hP : PoffR C M h q r Pq j0)
    (hmin : ∀ d, 1 ≤ d → d < q → PoffR C M h q r Pq d → j0 ≤ d) :
    jjSel C M h q r' Qm Rh ps = j0 := by
  have hiff := fun d => offProp_iff C M h q r r' Qm Rh ps Pq d hh hq hM hqQ hhqR hr' hrr hps hp3 hpq
  unfold jjSel
  refine selMin_eq List.nodup_range (List.mem_range.2 (by omega)) ?_ ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hj1, hjq⟩, (offTest_iff _ _ _ _ _ _ _ _ _).2 ((hiff j0).2 hP)⟩
  · intro d hd hPd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPd
    obtain ⟨⟨hd1, hdq⟩, hdt⟩ := hPd
    exact hmin d hd1 hdq ((hiff d).1 ((offTest_iff _ _ _ _ _ _ _ _ _).1 hdt))

#print axioms dist_ge_iff
#print axioms offProp_iff
#print axioms ptime_offTest
#print axioms ptime_jjSel
#print axioms jjSel_eq

end LonelyCxGap
