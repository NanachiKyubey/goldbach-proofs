import Goldbach.DoubleSieve3ProfileRegFiveC
import Goldbach.DoubleSieve3ProfileRegTwoC

/-! # DS3 · A2r: profile regularity (aggregator)

```lean
theorem Goldbach.ds3_rho_regular5_of : ds3_rho_regular5    -- `DoubleSieve3ProfileRegFiveC`
theorem Goldbach.ds3_rho_regular2_of : ds3_rho_regular2    -- `DoubleSieve3ProfileRegTwoC`
theorem Goldbach.ds3_rho_regular_of  : ds3_rho_regular     -- here, by addition (`ds3Rho = ds3Rho2 + ds3Rho5`)
```
No hypotheses: the two parts are proved outright (copy of the `2/15` chain `DoubleSieveProfile*`
with `524` cells, thin charge `256`, `ψ ≤ 1436` on five and `≤ 528` on two factors). -/

namespace Goldbach

open Finset

/-- Regularity of the whole profile `ds3Rho = ds3Rho2 + ds3Rho5`: size, support and variation add. -/
theorem ds3_rho_regular_of : ds3_rho_regular := by
  obtain ⟨C₂, hC₂, h₂⟩ := ds3_rho_regular2_of
  obtain ⟨C₅, hC₅, h₅⟩ := ds3_rho_regular5_of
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
    · unfold ds3Rho; linarith
    · unfold ds3Rho; linarith
    · by_cases h2 : ds3Rho2 τ X n = 0
      · have h5 : ds3Rho5 τ X n ≠ 0 := by
          intro h5; apply h; unfold ds3Rho; rw [h2, h5]; ring
        exact b2 h5
      · exact a2 h2
  · calc ∑ n ∈ Icc 1 (Y X), |ds3Rho τ X (n + 1) - ds3Rho τ X n|
        ≤ ∑ n ∈ Icc 1 (Y X), (|ds3Rho2 τ X (n + 1) - ds3Rho2 τ X n| +
            |ds3Rho5 τ X (n + 1) - ds3Rho5 τ X n|) := by
          refine sum_le_sum fun n _ => ?_
          have e : ds3Rho τ X (n + 1) - ds3Rho τ X n =
              (ds3Rho2 τ X (n + 1) - ds3Rho2 τ X n) + (ds3Rho5 τ X (n + 1) - ds3Rho5 τ X n) := by
            unfold ds3Rho; ring
          rw [e]
          exact abs_add_le _ _
      _ = (∑ n ∈ Icc 1 (Y X), |ds3Rho2 τ X (n + 1) - ds3Rho2 τ X n|) +
            ∑ n ∈ Icc 1 (Y X), |ds3Rho5 τ X (n + 1) - ds3Rho5 τ X n| := sum_add_distrib
      _ ≤ C₂ + C₅ := add_le_add V₂ V₅

end Goldbach
