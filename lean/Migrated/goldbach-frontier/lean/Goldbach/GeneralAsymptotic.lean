import Goldbach.GeneralCoefficient
import Goldbach.GeneralWeighted

/-! The weighted Goldbach asymptotic outside a sparse set. -/

namespace Goldbach

open Finset GeneralTargets
open scoped Classical

namespace GeneralTargets

lemma scaled_rpow_le {X : ℕ} {C lo hi : ℝ} (hx : 0 < x X) (hC : C ≤ x X ^ (hi - lo)) :
    C * x X ^ lo ≤ x X ^ hi := by
  calc
    _ ≤ x X ^ (hi - lo) * x X ^ lo := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

end GeneralTargets

/-- The weighted count has a power-saving error outside `O(X^θ)` dyadic targets. -/
theorem goldbach_asymptotic_third (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : 1 / 3 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter fun n =>
        (X : ℝ) ^ (1 - δ) < |goldbachR n - (n : ℝ) * singularTrunc ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ n|).card : ℝ)
        ≤ C * (X : ℝ) ^ θ := by
  let p := exponentsFor θ hθ
  let ε := coefficientSaving p
  let loss := ε / 2
  have hε : 0 < ε := coefficientSaving_pos p
  have hεupper : ε < 1 / 6 := coefficientSaving_lt_one_sixth p
  have hloss : 0 < loss := half_pos hε
  have hmargin₁ : 0 < ε - loss := by dsimp only [loss]; linarith only [hε]
  have hmargin₂ : 0 < 1 - loss - 5 / 6 := by dsimp only [loss]; linarith only [hεupper]
  obtain ⟨C, hC, hcoeff⟩ := coefficient_third_at H θ hθ
  obtain ⟨K, hK, hweighted⟩ := weighted_error H
  obtain ⟨Xa, _, ha⟩ := ps_log_budget_of 2 _ 0 hmargin₁
  obtain ⟨Xb, _, hb⟩ := ps_log_budget_of (2 * K) _ 4 hmargin₂
  let B (X : ℕ) := (Icc X (2 * X)).filter fun n =>
    (X : ℝ) ^ (1 - loss) < |goldbachR n - (n : ℝ) * singularTrunc ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ n|
  refine ⟨loss, hloss, dyadic_bound_of_eventually (B := B) (X₁ := max Xa Xb)
    (fun _ => filter_subset _ _) (by linarith only [hθ]) hC ?_⟩
  intro X hX hlarge
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hscale₁ : 2 * x X ^ (1 - ε) ≤ x X ^ (1 - loss) := by
    apply scaled_rpow_le hx
    rw [show 1 - loss - (1 - ε) = ε - loss by ring]
    simpa using ha X (by omega)
  have hscale₂ : 2 * (K * x X ^ (5 / 6 : ℝ) * L X ^ 4) ≤ x X ^ (1 - loss) := calc
    _ = (2 * K * L X ^ 4) * x X ^ (5 / 6 : ℝ) := by ring
    _ ≤ _ := scaled_rpow_le hx (by simpa [abs_of_pos (show 0 < 2 * K by positivity)] using hb X (by omega))
  have hsub : B X ⊆ (Icc X (2 * X)).filter (fun n =>
      (X : ℝ) ^ (1 - ε) ≤ |(addCount (f X) (f X) (Y X) n).re|) := by
    intro n hn
    obtain ⟨hrange, hB⟩ := mem_filter.mp hn
    have hn₁ : 1 ≤ n := (by omega : 1 ≤ X).trans (mem_Icc.mp hrange).1
    have hnY : n ≤ Y X := (mem_Icc.mp hrange).2
    let error := goldbachR n - (n : ℝ) * singularTrunc (Q₀ X) n
    let coeff := (addCount (f X) (f X) (Y X) n).re
    change x X ^ (1 - loss) < |error| at hB
    have hw : |error - coeff| ≤ K * x X ^ (5 / 6 : ℝ) * L X ^ 4 := hweighted X n hX hn₁ hnY
    have htriangle : |error| ≤ |coeff| + |error - coeff| := calc
      _ = |coeff + (error - coeff)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
    refine mem_filter.mpr ⟨hrange, ?_⟩
    change x X ^ (1 - ε) ≤ |coeff|
    linarith only [hB, hw, htriangle, hscale₁, hscale₂]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hcoeff X hX)

end Goldbach
