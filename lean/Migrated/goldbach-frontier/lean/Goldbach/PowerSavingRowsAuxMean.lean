import Goldbach.PowerSavingDefs

/-! Finite mean-square estimates for the cutoff modes and the shell residual. -/

namespace Goldbach.Rows

open Finset
open scoped Classical

theorem gridMean_nonneg (modulus : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) :
    0 ≤ gridMean modulus E Z :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem gridMean_mono (modulus : ℕ) {E G : Finset ℕ} (hEG : E ⊆ G) (Z : ℝ → ℂ) :
    gridMean modulus E Z ≤ gridMean modulus G Z :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hEG fun _ _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)

theorem gridMean_sdiff_add (modulus : ℕ) {E G : Finset ℕ} (hGE : G ⊆ E) (Z : ℝ → ℂ) :
    gridMean modulus (E \ G) Z + gridMean modulus G Z = gridMean modulus E Z := by
  rw [gridMean, gridMean, gridMean, ← add_div, sum_sdiff hGE]

theorem gridMean_add_le (modulus : ℕ) (E : Finset ℕ) (Z U : ℝ → ℂ) :
    gridMean modulus E (fun α => Z α + U α) ≤
      2 * gridMean modulus E Z + 2 * gridMean modulus E U := by
  unfold gridMean
  calc
    _ ≤ (∑ k ∈ E, (2 * ‖Z (gridPoint modulus k)‖ ^ 2 +
        2 * ‖U (gridPoint modulus k)‖ ^ 2)) / (modulus : ℝ) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith only [sq_nonneg (‖Z (gridPoint modulus k)‖ - ‖U (gridPoint modulus k)‖)]
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

private lemma weighted_norm_sum_sq_le {ι : Type*} (I : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ‖∑ i ∈ I, (w i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ I, w i) * ∑ i ∈ I, w i * ‖z i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ I, (w i : ℂ) * z i‖ ≤ ∑ i ∈ I, w i * ‖z i‖ :=
    norm_sum_le_of_le _ fun i hi => by rw [norm_mul, Complex.norm_of_nonneg (hw i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul I hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

/-- A uniform mean-square bound for the terms costs the square of their total weight. -/
theorem gridMean_weighted_sum_le {ι : Type*} (modulus : ℕ) (E : Finset ℕ) (I : Finset ι)
    (w : ι → ℝ) (Z : ι → ℝ → ℂ) (B : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hZ : ∀ i ∈ I, gridMean modulus E (Z i) ≤ B) :
    gridMean modulus E (fun α => ∑ i ∈ I, (w i : ℂ) * Z i α) ≤ (∑ i ∈ I, w i) ^ 2 * B := by
  calc
    _ ≤ (∑ k ∈ E, (∑ i ∈ I, w i) * ∑ i ∈ I, w i * ‖Z i (gridPoint modulus k)‖ ^ 2) /
        (modulus : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun k _ =>
        weighted_norm_sum_sq_le I w (fun i => Z i (gridPoint modulus k)) hw) (Nat.cast_nonneg _)
    _ = ((∑ i ∈ I, w i) * ∑ i ∈ I, w i * ∑ k ∈ E, ‖Z i (gridPoint modulus k)‖ ^ 2) /
        (modulus : ℝ) := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ = (∑ i ∈ I, w i) * ∑ i ∈ I, w i * gridMean modulus E (Z i) := by
      simp only [gridMean, mul_div_assoc, sum_div]
    _ ≤ (∑ i ∈ I, w i) * ∑ i ∈ I, w i * B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hZ i hi) (hw i hi))
        (sum_nonneg hw)
    _ = _ := by rw [← sum_mul]; ring

end Goldbach.Rows
