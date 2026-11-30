import Mathlib

open MeasureTheory

-- child 1 en: Uniform unit-interval second moment for von Mangoldt Fourier sums with any real coefficient weight between zero and one.
-- child 1 zh: 对任意取值在零与一之间的实权函数，控制冯曼戈尔特傅里叶和在单位区间上的二阶矩。
-- child 2 en: Bound the minor-arc integral of the squared amplitude times its positive excess above the squared logarithmic threshold.
-- child 2 zh: 在次弧上估计平方振幅与其超出对数阈值部分之积的积分。

theorem Conjectures.Cuts.Cut4ce3e716faf2398e34224b78
    (h₁ : ∀ (X : ℕ), 1 ≤ X → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n ∧ w n ≤ 1) →
      (∫ t in (0 : ℝ)..1, ‖∑ n ∈ Finset.range (X + 1),
        ((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ) *
          fourier (n : ℤ) (t : AddCircle (1 : ℝ))‖ ^ 2) ≤
        (Real.log 4 + 4) * (X : ℝ) * Real.log (X : ℝ))
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ κ : ℝ, (4 / 9 : ℝ) < κ ∧ κ < (9 / 20 : ℝ) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
        (∫ t in (0 : ℝ)..1, ((x2 κ X)ᶜ.indicator
          (fun u => ‖x1 X u‖ ^ 2 * max (‖x1 X u‖ ^ 2 -
            (X : ℝ) ^ (3 / 2 : ℝ) * Real.log (X : ℝ) ^ 99) 0)) t)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100) : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x3 : ℝ), (4 / 9 : ℝ) < x3 ∧ x3 < (9 / 20 : ℝ) ∧ ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, intervalIntegral (((x2 x3 x6)ᶜ ∩ {x8 : ℝ | (↑x6 : ℝ) ^ (3 / 4 : ℝ) < ‖x1 x6 x8‖}).indicator fun (x8 : ℝ) => ‖x1 x6 x8‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) := by

  have goldbach_excess_bound (f : ℝ → ℂ) (hf : Continuous f)
      (s : Set ℝ) (hs : MeasurableSet s) (V B : ℝ) (hB : 0 ≤ B) :
      (∫ t in (0 : ℝ)..1,
        ((s ∩ {t | V < ‖f t‖}).indicator (fun u => ‖f u‖ ^ 4)) t) ≤
        B * (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) +
          ∫ t in (0 : ℝ)..1,
            (s.indicator (fun u => ‖f u‖ ^ 2 * max (‖f u‖ ^ 2 - B) 0)) t := by
    let excess := fun t : ℝ => ‖f t‖ ^ 2 * max (‖f t‖ ^ 2 - B) 0
    let region := s ∩ {t | V < ‖f t‖}
    have hregion : MeasurableSet region := hs.inter (measurableSet_lt measurable_const hf.norm.measurable)
    have hEx : Continuous excess :=
      (hf.norm.pow 2).mul (((hf.norm.pow 2).sub continuous_const).max continuous_const)
    have indI {g : ℝ → ℝ} (hg : Continuous g) {A : Set ℝ} (hA : MeasurableSet A) :
        IntervalIntegrable (A.indicator g) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        ((hg.intervalIntegrable (μ := volume) 0 1).1.indicator hA)
    have iMain : IntervalIntegrable (fun t => B * ‖f t‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (hf.norm.pow 2)).intervalIntegrable ..
    have iEx := indI hEx hs
    have iReg := indI (hf.norm.pow 4) hregion
    change (∫ t in (0 : ℝ)..1, region.indicator (fun u => ‖f u‖ ^ 4) t) ≤
      B * (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) + ∫ t in (0 : ℝ)..1, s.indicator excess t
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add iMain iEx]
    apply intervalIntegral.integral_mono zero_le_one iReg (iMain.add iEx)
    intro t
    change region.indicator (fun u => ‖f u‖ ^ 4) t ≤ B * ‖f t‖ ^ 2 + s.indicator excess t
    by_cases hr : t ∈ region
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show t ∈ s from hr.1)]
      have same := mul_le_mul_of_nonneg_left (le_max_left (‖f t‖ ^ 2 - B) 0) (sq_nonneg ‖f t‖)
      dsimp [excess]
      linarith [show ‖f t‖ ^ 2 * (‖f t‖ ^ 2 - B) = ‖f t‖ ^ 4 - B * ‖f t‖ ^ 2 by ring]
    · rw [Set.indicator_of_notMem hr]
      apply add_nonneg (mul_nonneg hB (sq_nonneg _))
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht]
        exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
      · rw [Set.indicator_of_notMem ht]
  intro S A
  obtain ⟨κ, lower, upper, C, hC, N, tail⟩ := h₂
  refine ⟨κ, lower, upper, Real.log 4 + 4 + C, by positivity, max 1 N, ?_⟩
  intro X hX
  have one : 1 ≤ X := (le_max_left ..).trans hX
  have xpos : 0 < (X : ℝ) := by exact_mod_cast one
  have logpos : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast one)
  let w (n : ℕ) := Real.smoothTransition (16 * ((n : ℝ) / X) - 1) *
    Real.smoothTransition (15 - 16 * ((n : ℝ) / X))
  have hw (n : ℕ) : 0 ≤ w n ∧ w n ≤ 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩
  have energy : (∫ t in (0 : ℝ)..1, ‖S X t‖ ^ 2) ≤
      (Real.log 4 + 4) * (X : ℝ) * Real.log X := h₁ X one w hw
  have continuousS : Continuous (S X) := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul ((fourier (n : ℤ)).continuous.comp (by fun_prop))
  have measurableA : MeasurableSet (A κ X) := by
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    split
    · exact measurableSet_Icc
    · exact MeasurableSet.empty
  let B := (X : ℝ) ^ (3 / 2 : ℝ) * (Real.log X) ^ 99
  have bpos : 0 ≤ B := mul_nonneg (Real.rpow_nonneg xpos.le _) (pow_nonneg logpos _)
  have scale : (X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) = (X : ℝ) ^ (5 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add xpos]
    norm_num
  have bulk : B * (∫ t in (0 : ℝ)..1, ‖S X t‖ ^ 2) ≤
      (Real.log 4 + 4) * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100 := by
    calc
      _ ≤ B * ((Real.log 4 + 4) * (X : ℝ) * Real.log X) :=
        mul_le_mul_of_nonneg_left energy bpos
      _ = (Real.log 4 + 4) * ((X : ℝ) ^ (3 / 2 : ℝ) * X) * Real.log (X : ℝ) ^ 100 := by
        dsimp [B]
        ring
      _ = _ := by rw [scale]
  have residual := tail X ((le_max_right ..).trans hX)
  exact (goldbach_excess_bound (S X) continuousS (A κ X)ᶜ measurableA.compl
    ((X : ℝ) ^ (3 / 4 : ℝ)) B bpos).trans
      ((add_le_add bulk residual).trans_eq (by ring))
