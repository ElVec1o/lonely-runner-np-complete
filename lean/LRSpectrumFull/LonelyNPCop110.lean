import Mathlib
import LRSpectrumFull.LonelyNPCoprime
import LRSpectrumFull.LonelyNPCert10

/-!
# Pairwise coprime speeds, row `1/10`

This file adds the corollary for the row `δ = 1/10` of the certificate table, in the same form as
`coprime_3_8` and `coprime_gap`.  It instantiates `coprimeall_reduction` with the certificate
`cert_1_10` (`ϖ = 11`, `r = 2`, `P = P10`, `ϖ η = 1/110`).  Nothing else is proved here.
-/

open Finset LonelyNP LonelyNPCoprime LonelyNPCert10

namespace LonelyNPCop110

/-- **Corollary (row `1/10`).**  For every base set `A` without multiples of `11` and `μ > 0` the
pairwise coprime set `V = P10 ∪ {Q a + 11}` satisfies: `A` lonely at `1/10 + μ` ⇒ `V` lonely at
`1/10`; `V` lonely at `1/10` ⇒ `A` lonely at `1/10 - 1/110`. -/
theorem coprime_1_10 (A : Finset ℕ) (hA : ∀ a ∈ A, ¬ 11 ∣ a) {μ : ℝ} (hμ : 0 < μ) :
    ∃ s : ℕ, PairCop (P10 ∪ liftSet (liftQ 11 A P10 s) 11 A) ∧
      (Lonely A (1 / 10 + μ) → Lonely (P10 ∪ liftSet (liftQ 11 A P10 s) 11 A) (1 / 10)) ∧
      (Lonely (P10 ∪ liftSet (liftQ 11 A P10 s) 11 A) (1 / 10) →
        Lonely A (1 / 10 - 1 / 110)) := by
  obtain ⟨s, -, h1, h2, h3⟩ :=
    coprimeall_reduction cert_1_10 hμ (ζ := 1 / 110) (by norm_num) A hA
  have e : ((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = 1 / 10 := by norm_num
  rw [e] at h2 h3
  exact ⟨s, h1, h2, h3⟩

#print axioms coprime_1_10

end LonelyNPCop110
