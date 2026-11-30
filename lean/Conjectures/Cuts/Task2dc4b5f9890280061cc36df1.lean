import Mathlib

open MeasureTheory

/-!
Indicator of a product of two continuous functions on a measurable set: square
integrability on the unit interval and the bound by the product of the pointwise
square bound of the first factor and the integral square bound of the second.
-/

namespace Conjectures.Cuts.Task2dc4b5f9890280061cc36df1_aux

end Conjectures.Cuts.Task2dc4b5f9890280061cc36df1_aux

theorem Conjectures.Cuts.Task2dc4b5f9890280061cc36df1 : ∀ (x1 : Set ℝ) (x2 x3 : ℝ → ℂ) (x4 x5 : ℝ),   MeasurableSet x1 →     Continuous x2 →       Continuous x3 →         (0 : ℝ) ≤ x4 →           (0 : ℝ) ≤ x5 →             (∀ x11 ∈ Set.Icc (0 : ℝ) (1 : ℝ) ∩ x1, ‖x2 x11‖ ^ (2 : ℕ) ≤ x4) →               ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x3 x12‖ ^ (2 : ℕ) ≤ x5 →                 have x13 : ℝ → ℂ := x1.indicator fun (x13 : ℝ) => x2 x13 * x3 x13;                 MeasureTheory.MemLp x13 (2 : ENNReal) (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))) ∧ ∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x13 x14‖ ^ (2 : ℕ) ≤ x4 * x5 := by
  intro x1 x2 x3 x4 x5 hx1 hc2 hc3 hx4 hx5 hpt hint x13
  have hcont : Continuous (fun t : ℝ => x2 t * x3 t) := hc2.mul hc3
  have hx13m : Measurable x13 := by
    show Measurable (x1.indicator fun t : ℝ => x2 t * x3 t)
    exact hcont.measurable.indicator hx1
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc3.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (x2 0)) (hM 0 ⟨by norm_num, by norm_num⟩)
  have hN0 : 0 ≤ N := le_trans (norm_nonneg (x3 0)) (hN 0 ⟨by norm_num, by norm_num⟩)
  have hptw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x13 t‖ ^ (2 : ℕ) ≤ x4 * ‖x3 t‖ ^ (2 : ℕ) := by
    intro t ht
    by_cases hm : t ∈ x1
    · have hval : x13 t = x2 t * x3 t := by
        show x1.indicator (fun s : ℝ => x2 s * x3 s) t = x2 t * x3 t
        exact Set.indicator_of_mem hm _
      rw [hval, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (hpt t ⟨ht, hm⟩) (sq_nonneg _)
    · have hval : x13 t = 0 := by
        show x1.indicator (fun s : ℝ => x2 s * x3 s) t = 0
        exact Set.indicator_of_notMem hm _
      rw [hval, norm_zero, zero_pow (by norm_num)]
      exact mul_nonneg hx4 (sq_nonneg _)
  have hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖x13 t‖ ≤ M * N := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    by_cases hm : t ∈ x1
    · have hval : x13 t = x2 t * x3 t := by
        show x1.indicator (fun s : ℝ => x2 s * x3 s) t = x2 t * x3 t
        exact Set.indicator_of_mem hm _
      rw [hval, norm_mul]
      exact mul_le_mul (hM t ht') (hN t ht') (norm_nonneg _) hM0
    · have hval : x13 t = 0 := by
        show x1.indicator (fun s : ℝ => x2 s * x3 s) t = 0
        exact Set.indicator_of_notMem hm _
      rw [hval, norm_zero]
      exact mul_nonneg hM0 hN0
  have hmem : MemLp x13 (2 : ENNReal)
      (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound hx13m.aestronglyMeasurable (M * N) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hbd t ht
  refine ⟨hmem, ?_⟩
  have hg : IntervalIntegrable (fun t : ℝ => x4 * ‖x3 t‖ ^ (2 : ℕ))
      MeasureTheory.MeasureSpace.volume 0 1 :=
    (continuous_const.mul (hc3.norm.pow 2)).intervalIntegrable 0 1
  have hf : IntervalIntegrable (fun t : ℝ => ‖x13 t‖ ^ (2 : ℕ))
      MeasureTheory.MeasureSpace.volume 0 1 := by
    refine ⟨?_, ?_⟩
    · have hgi : Integrable (fun t : ℝ => x4 * ‖x3 t‖ ^ (2 : ℕ))
          (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) 1)) := hg.1
      have hfm : Measurable (fun t : ℝ => ‖x13 t‖ ^ (2 : ℕ)) :=
        (continuous_pow (2 : ℕ)).measurable.comp hx13m.norm
      refine hgi.mono hfm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 : ‖x13 t‖ ^ (2 : ℕ) ≤ x4 * ‖x3 t‖ ^ (2 : ℕ) :=
        hptw t (Set.Ioc_subset_Icc_self ht)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [Real.norm_of_nonneg (mul_nonneg hx4 (sq_nonneg _))]
      exact h1
    · rw [Set.Ioc_eq_empty (by norm_num)]
      exact integrableOn_empty
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hf hg hptw
  rw [intervalIntegral.integral_const_mul] at hmono
  exact le_trans hmono (mul_le_mul_of_nonneg_left hint hx4)
