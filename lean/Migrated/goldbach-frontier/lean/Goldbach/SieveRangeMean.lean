import Goldbach.SieveRangeMeanAuxCost

/-! The positive mean of the signed rough-number minorant on the physical interval. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

/-- The prime contribution exceeds the two composite losses by at least `X / 64`. -/
theorem sr_mean_of : sr_mean := by
  intro H p
  obtain ⟨Xs, hXs, hs⟩ := sr_signs_of p
  obtain ⟨Xp, _, hp⟩ := sr_prime_inputs_of H
  obtain ⟨Xc, _, hc⟩ := sr_composite_cost_of H p
  refine ⟨max Xs (max Xp Xc), hXs.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hW := hs X ((le_max_left _ _).trans hX)
  have hrest := (le_max_right Xs (max Xp Xc)).trans hX
  have hprime := (hp X ((le_max_left Xp Xc).trans hrest)).1
  obtain ⟨h₂, h₃⟩ := hc X ((le_max_right Xp Xc).trans hrest)
  have hprimeSum : Real.log (x X) * (srPrimeSlice X 1).card =
      ∑ n ∈ srI X, if n.Prime then Real.log (x X) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    simp [srPrimeSlice, srI]
  have hsplit : srMass X p =
      Real.log (x X) * (srPrimeSlice X 1).card - srLoss X p 2 - srLoss X p 3 := by
    simp only [srMass, hprimeSum, srLoss, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    by_cases hnp : n.Prime
    · simp [hnp, (hW n).2.1 hn hnp]
    · by_cases hw : srW X p n = 0
      · simp [hw, hnp]
      · have hrough := (hW n).2.2.2.1 hw
        rcases (hW n).2.2.2.2 hn hnp hrough with hlen | hlen <;> simp [hnp, hlen]
  rw [hsplit]
  linarith only [hprime, h₂, h₃]

end
end Goldbach
