import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Finset MeasureTheory
namespace GBLinnikMajorAnalyticWeightedGram

/-- Finite symmetric Schur bound with a different upper bound for each row. -/
theorem schur {ι : Type*} (s : Finset ι) (k : ι → ι → ℝ) (c : ι → ℝ) (B : ι → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    (hB : ∀ i ∈ s, (∑ j ∈ s, k i j) ≤ B i) :
    (∑ i ∈ s, ∑ j ∈ s, k i j * (c i * c j)) ≤ ∑ i ∈ s, B i * c i ^ 2 := by
  have hSwap : (∑ i ∈ s, ∑ j ∈ s, k i j * c j^2) =
      ∑ i ∈ s, ∑ j ∈ s, k i j * c i^2 := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, k i j * ((c i^2+c j^2)/2) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c i-c j)]) (hk i hi j hj)
    _ = ∑ i ∈ s, ∑ j ∈ s, k i j * c i^2 := by
      simp_rw [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
      rw [hSwap]
      ring
    _ ≤ _ := by
      simp_rw [← sum_mul]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hB i hi) (sq_nonneg _))

/-- Bounded row sums of the finite integrated Gram kernel control the square of the zero sum. -/
theorem gram_energy {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (F : ι → X → ℂ) (c : ι → ℂ) (k : ι → ι → ℝ) (B : ι → ℝ)
    (hi : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => F i x * star (F j x)) μ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, ‖∫ x, F i x * star (F j x) ∂μ‖ ≤ k i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    (hB : ∀ i ∈ s, (∑ j ∈ s, k i j) ≤ B i) :
    (∫ x, ‖∑ i ∈ s, c i * F i x‖^2 ∂μ) ≤ ∑ i ∈ s, B i * ‖c i‖^2 := by
  have h : (∫ x, ((‖∑ i ∈ s, c i * F i x‖^2 : ℝ):ℂ) ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * star (c j) * (∫ x, F i x * star (F j x) ∂μ) := by
    simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def, star_sum,
      sum_mul, mul_sum]
    have hI (x : X) (i j : ι) :
        c i * F i x * star (c j * F j x) =
          (c i * star (c j)) * (F i x * star (F j x)) := by
      rw [star_mul]; ring
    simp_rw [hI]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i hsi
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · exact fun j hsj => (hi i hsi j hsj).const_mul _
    · exact fun i hsi => integrable_finsetSum _ (fun j hsj => (hi i hsi j hsj).const_mul _)
  have hcast : ((∫ x, ‖∑ i ∈ s, c i * F i x‖^2 ∂μ : ℝ):ℂ) =
      ∫ x, ((‖∑ i ∈ s, c i * F i x‖^2 : ℝ):ℂ) ∂μ := integral_complex_ofReal.symm
  have h0 : 0 ≤ ∫ x, ‖∑ i ∈ s, c i * F i x‖^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  calc
    _ = ‖((∫ x, ‖∑ i ∈ s, c i * F i x‖^2 ∂μ : ℝ):ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, k i j * (‖c i‖ * ‖c j‖) := by
      rw [hcast,h]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hsi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hsj
      rw [norm_mul,norm_mul,norm_star,mul_comm]
      exact mul_le_mul_of_nonneg_right (hk i hsi j hsj) (by positivity)
    _ ≤ _ := schur s k (fun i => ‖c i‖) B
      (fun i hsi j hsj => (norm_nonneg _).trans (hk i hsi j hsj)) hs hB

end GBLinnikMajorAnalyticWeightedGram

#print axioms GBLinnikMajorAnalyticWeightedGram.gram_energy
