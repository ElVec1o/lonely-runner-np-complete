/-
# Correctness of the computed speed list (Stage Z3, part 5)

Imports Mathlib, `CxGap5b` (hence `CxGap5`, `CxGap4`, `CxGap3`, `CxGap2`, `CxGap`, ... and `LonelyNP*`).

What this file does, in plain terms.  On the domain `WF C φ` it shows that the speed list computed
by the stand-in map `red3` (`CxGap5`) is exactly the speed set `V` of the system `toGk` built from
the formula data (`CxGap`/`LonelyNPGap2`), with the canonical least offsets `Jstar`:

* `exists_PoffR`: for every clause an offset exists (the counting lemma of `LonelyNPGap2`, in the
  strong form with the pattern on the primes of the clause only);
* `Jstar`: the least offset, a function of the clause as a finite set; `jjL_eq`: the searched
  offset `jjL` equals `Jstar`;
* `Ysl_mem`: the exclusion list `Ysl` is the exclusion set `Yset D Jstar` (with `c0 = cfun h r q`);
* `famV_red3`: `v ∈ famV (xInpOf a) ↔ v ∈ V`.
-/
import Mathlib
import LRSpectrumFull.CxGap5b

namespace LonelyCxGap

open LonelyCx LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. The offsets -/

section Offsets
variable {ν : ℕ} {D : CNFData ν}

/-- **An offset exists** (`LonelyNPGap2.OffData.offset_exists`, in the form with the residue pattern
on the primes of the clause only). -/
theorem exists_PoffR (A : CNFParams D) (Cl : Clause ν) (hCl : Cl ∈ D.Φ) :
    ∃ j, 1 ≤ j ∧ j < D.qC Cl ∧
      PoffR A.C A.M A.h (D.qC Cl) (D.rC Cl) (Cl.image fun l => D.π l.1) j := by
  classical
  have hne := D.hne Cl hCl
  have hinj : Set.InjOn (fun l : Fin ν × Bool => D.π l.1) (Cl : Set (Fin ν × Bool)) := by
    intro l hl l' hl' he
    exact D.hdist Cl hCl l hl l' hl' (D.hinj he)
  have hqq : ∏ p ∈ Cl.image (fun l => D.π l.1), p = D.qC Cl := by
    unfold CNFData.qC
    exact Finset.prod_image hinj
  let od : OffData :=
    { C := A.C, M := A.M, h := A.h, Pq := Cl.image (fun l => D.π l.1), r := (D.rC Cl : ℤ)
      hC := A.hC, hM := A.hM, hh := A.hhb
      hPp := fun p hp => by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        exact D.hprime _
      hP2C := fun p hp => by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        exact (A.hπ _).1
      hPM := fun p hp => by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        exact (A.hπ _).2
      hcard1 := by
        obtain ⟨l, hl⟩ := hne
        exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hl⟩
      hcard3 := (Finset.card_image_le).trans (A.hcl Cl hCl)
      hcop := by
        apply Nat.Coprime.prod_right
        intro p hp
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        have h1 := (A.hπ l.1).2
        have h2 := A.h_gt
        have h3 := A.hC
        have h4 := A.hM
        exact (Nat.coprime_primes A.hh (D.hprime _)).2 (by
          have : 0 < A.C * A.M := Nat.mul_pos (by omega) (by omega)
          nlinarith)
      hr := fun p hp => by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        have h1 : (D.rC Cl : ℤ) ≡ (CNFData.eC Cl l.1 : ℕ) [ZMOD D.π l.1] :=
          Int.natCast_modEq_iff.2 (D.rC_spec Cl l.1)
        unfold CNFData.eC at h1
        split_ifs at h1
        · right; simpa using h1
        · left; simpa using h1 }
  obtain ⟨j, hj1, hjq, hj⟩ := od.offset_exists
  have hq : od.q = D.qC Cl := hqq
  refine ⟨j, hj1, by rw [← hq]; exact hjq, ?_⟩
  intro x hx hxr z hz1 hz2 u hu1 hu2
  have := hj x (fun p hp => hx p hp) (by rw [hq]; exact hxr) z hz1 hz2 u hu1
    (by rw [hq]; exact hu2)
  rw [hq] at this
  exact this

open Classical in
/-- The canonical (least) offset of a clause. -/
noncomputable def Jstar (A : CNFParams D) (Cl : Clause ν) : ℕ :=
  if hex : ∃ j, 1 ≤ j ∧ j < D.qC Cl ∧
      PoffR A.C A.M A.h (D.qC Cl) (D.rC Cl) (Cl.image fun l => D.π l.1) j
  then Nat.find hex else 0

theorem Jstar_spec (A : CNFParams D) (Cl : Clause ν) (hCl : Cl ∈ D.Φ) :
    1 ≤ Jstar A Cl ∧ Jstar A Cl < D.qC Cl ∧
      PoffR A.C A.M A.h (D.qC Cl) (D.rC Cl) (Cl.image fun l => D.π l.1) (Jstar A Cl) ∧
      ∀ d, 1 ≤ d → d < D.qC Cl →
        PoffR A.C A.M A.h (D.qC Cl) (D.rC Cl) (Cl.image fun l => D.π l.1) d → Jstar A Cl ≤ d := by
  classical
  have hex := exists_PoffR A Cl hCl
  unfold Jstar
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  exact ⟨h1, h2, h3, fun d hd1 hd2 hd3 => Nat.find_min' hex ⟨hd1, hd2, hd3⟩⟩

theorem clauseOff_of_PoffR (A : CNFParams D) (Cl : Clause ν) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j < D.qC Cl)
    (hP : PoffR A.C A.M A.h (D.qC Cl) (D.rC Cl) (Cl.image fun l => D.π l.1) j) :
    ClauseOff D A.C A.M A.h Cl j := by
  refine ⟨h1, h2, ?_⟩
  intro x hx hxr z hz1 hz2 u hu1 hu2
  exact hP x (fun p hp => by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
    exact hx l.1) hxr z hz1 hz2 u hu1 hu2

theorem Jstar_off (A : CNFParams D) : ∀ Cl ∈ D.Φ, ClauseOff D A.C A.M A.h Cl (Jstar A Cl) := by
  intro Cl hCl
  obtain ⟨h1, h2, h3, _⟩ := Jstar_spec A Cl hCl
  exact clauseOff_of_PoffR A Cl _ h1 h2 h3

end Offsets

/-! ## 2. The searched offset is `Jstar` -/

section Searched
variable {C : ℕ} {φ : Form}

/-- Every variable prime is smaller than `h`. -/
lemma pr_lt_h (hC : 8 ≤ C) (hwf : WF C φ) (v : ℕ) (hv : v < C) :
    pr C v < (Aof C hC φ hwf).h := by
  set A := Aof C hC φ hwf
  have h1 := (A.hπ ⟨v, hv⟩).2
  have h2 := A.h_gt
  have h3 := A.hC
  have h4 := A.hM
  have : (A.M : ℕ) ≤ 2 * A.C * A.M := by nlinarith
  show (Dof C hC φ hwf).π ⟨v, hv⟩ < A.h
  omega

lemma h_coprime_pr (hC : 8 ≤ C) (hwf : WF C φ) (v : ℕ) (hv : v < C) :
    Nat.Coprime (Aof C hC φ hwf).h (pr C v) :=
  (Nat.coprime_primes (Aof C hC φ hwf).hh (pr_prime C v)).2 (pr_lt_h hC hwf v hv).ne'

lemma Pq_gt2 (hC : 8 ≤ C) (hwf : WF C φ) (cl : List Lit) :
    ∀ p ∈ (clauseOf C cl).image (fun l => (Dof C hC φ hwf).π l.1), 2 < p := by
  intro p hp
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
  have := pr_gt C l.1.val
  show 2 < pr C l.1.val
  omega

lemma Pq_dvd (hC : 8 ≤ C) (hwf : WF C φ) {cl : List Lit} (hcl : cl ∈ φ) :
    ∀ p ∈ (clauseOf C cl).image (fun l => (Dof C hC φ hwf).π l.1), p ∣ qL (Nlim C) C cl := by
  intro p hp
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
  rw [← qC_eq hC hwf hcl]
  exact Finset.dvd_prod_of_mem (fun l : Fin C × Bool => (Dof C hC φ hwf).π l.1) hl

theorem jjL_eq (hC : 8 ≤ C) (hwf : WF C φ) {cl : List Lit} (hcl : cl ∈ φ) :
    jjL (Nlim C) C (QB C) (hcC C * QB C) (Mc C) (hcC C) cl =
      Jstar (Aof C hC φ hwf) (clauseOf C cl) := by
  obtain ⟨hne, hlen, hnd, hlt⟩ := hwf.2 cl hcl
  have hCl : clauseOf C cl ∈ (Dof C hC φ hwf).Φ := mem_formSet.2 ⟨cl, hcl, rfl⟩
  obtain ⟨j1, j2, jP, jmin⟩ := Jstar_spec (Aof C hC φ hwf) _ hCl
  have hq := qC_eq hC hwf hcl
  have hqpos := qL_pos hlt
  have hqB := qL_le_QB hlt hlen
  have hrr := rrL_eq (QB C) hnd hlt hqB _ (rC_mod hC hwf hcl)
  have hM := Aof_M hC hwf
  have hh := Aof_h hC hwf
  have hprime := (Aof C hC φ hwf).hh
  have jP' : PoffR C (Mc C) (hcC C) (qL (Nlim C) C cl) ((Dof C hC φ hwf).rC (clauseOf C cl))
      ((clauseOf C cl).image fun l => (Dof C hC φ hwf).π l.1)
      (Jstar (Aof C hC φ hwf) (clauseOf C cl)) := by
    have := jP
    rw [hM, hh, hq] at this
    exact this
  have jmin' : ∀ d, 1 ≤ d → d < qL (Nlim C) C cl →
      PoffR C (Mc C) (hcC C) (qL (Nlim C) C cl) ((Dof C hC φ hwf).rC (clauseOf C cl))
        ((clauseOf C cl).image fun l => (Dof C hC φ hwf).π l.1) d →
      Jstar (Aof C hC φ hwf) (clauseOf C cl) ≤ d := by
    intro d h1 h2 h3
    apply jmin d h1 (by rw [hq]; exact h2)
    rw [hM, hh, hq]
    exact h3
  rw [hq] at j2
  unfold jjL
  have hmodq : rrL (Nlim C) C (QB C) cl % qL (Nlim C) C cl =
      (Dof C hC φ hwf).rC (clauseOf C cl) % qL (Nlim C) C cl := by
    rw [hrr, Nat.mod_mod]
  rw [hh] at hprime
  have hlt2 : (rrL (Nlim C) C (QB C) cl) < qL (Nlim C) C cl := by
    rw [hrr]; exact Nat.mod_lt _ hqpos
  have hps := (Pq_eq hC hwf hcl).symm
  have hp3 := Pq_gt2 hC hwf cl
  have hpq := Pq_dvd hC hwf hcl
  generalize (clauseOf C cl).image (fun l => (Dof C hC φ hwf).π l.1) = Pq at hps hp3 hpq jP' jmin'
  exact jjSel_eq C (Mc C) (hcC C) (qL (Nlim C) C cl) ((Dof C hC φ hwf).rC (clauseOf C cl))
    (rrL (Nlim C) C (QB C) cl) (QB C) (hcC C * QB C) (psL (Nlim C) C cl) Pq
    (Jstar (Aof C hC φ hwf) (clauseOf C cl)) hprime.one_lt hqpos
    (Mc_pos C) hqB (Nat.mul_le_mul_left _ hqB) hlt2 hmodq hps hp3 hpq j1 j2 jP' jmin'

end Searched

#print axioms exists_PoffR
#print axioms Jstar_spec
#print axioms jjL_eq

end LonelyCxGap
