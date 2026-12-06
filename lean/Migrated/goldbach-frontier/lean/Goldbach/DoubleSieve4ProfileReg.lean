import Goldbach.DoubleSieve4ProfileRegFiveC
import Goldbach.DoubleSieve4ProfileRegTwoC

/-! # DS4 · A2r: profile regularity (aggregator)

```lean
theorem Goldbach.ds4_rho_regular5_of : ds4_rho_regular5    -- `DoubleSieve4ProfileRegFiveC`
theorem Goldbach.ds4_rho_regular2_of : ds4_rho_regular2    -- `DoubleSieve4ProfileRegTwoC`
theorem Goldbach.ds4_rho_regular_of  : ds4_rho_regular     -- here, by addition (`ds4Rho = ds4Rho2 + ds4Rho5`)
```
No hypotheses: the two parts are proved outright (copy of the `2/15` chain `DoubleSieveProfile*`
with `641` cells, thin charge `256`, `ψ ≤ 1436` on five and `≤ 528` on two factors). -/

namespace Goldbach

open Finset

/-- Regularity of the whole profile `ds4Rho = ds4Rho2 + ds4Rho5`: size, support and variation add. -/
theorem ds4_rho_regular_of : ds4_rho_regular := by
  obtain ⟨C₂, hC₂, h₂⟩ := ds4_rho_regular2_of
  obtain ⟨C₅, hC₅, h₅⟩ := ds4_rho_regular5_of
  refine ⟨C₂ + C₅, add_pos hC₂ hC₅, fun τ hτ => ?_⟩
  obtain ⟨X₂, hX₂, H₂⟩ := h₂ τ hτ
  obtain ⟨X₅, hX₅, H₅⟩ := h₅ τ hτ
  refine ⟨max X₂ X₅, le_trans hX₂ (le_max_left _ _), fun X hX => ?_⟩
  obtain ⟨A₂, V₂⟩ := H₂ X ((le_max_left _ _).trans hX)
  obtain ⟨A₅, V₅⟩ := H₅ X ((le_max_right _ _).trans hX)
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨a0, a1, a2⟩ := A₂ n
    obtain ⟨b0, b1, b2⟩ := A₅ n
    refine ⟨?_, ?_, fun h => ?_⟩
    · unfold ds4Rho; linarith
    · unfold ds4Rho; linarith
    · by_cases h2 : ds4Rho2 τ X n = 0
      · have h5 : ds4Rho5 τ X n ≠ 0 := by
          intro h5; apply h; unfold ds4Rho; rw [h2, h5]; ring
        exact b2 h5
      · exact a2 h2
  · calc ∑ n ∈ Icc 1 (Y X), |ds4Rho τ X (n + 1) - ds4Rho τ X n|
        ≤ ∑ n ∈ Icc 1 (Y X), (|ds4Rho2 τ X (n + 1) - ds4Rho2 τ X n| +
            |ds4Rho5 τ X (n + 1) - ds4Rho5 τ X n|) := by
          refine sum_le_sum fun n _ => ?_
          have e : ds4Rho τ X (n + 1) - ds4Rho τ X n =
              (ds4Rho2 τ X (n + 1) - ds4Rho2 τ X n) + (ds4Rho5 τ X (n + 1) - ds4Rho5 τ X n) := by
            unfold ds4Rho; ring
          rw [e]
          exact abs_add_le _ _
      _ = (∑ n ∈ Icc 1 (Y X), |ds4Rho2 τ X (n + 1) - ds4Rho2 τ X n|) +
            ∑ n ∈ Icc 1 (Y X), |ds4Rho5 τ X (n + 1) - ds4Rho5 τ X n| := sum_add_distrib
      _ ≤ C₂ + C₅ := add_le_add V₂ V₅

end Goldbach
