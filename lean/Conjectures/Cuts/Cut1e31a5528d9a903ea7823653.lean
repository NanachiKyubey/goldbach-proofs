import Mathlib
import Conjectures.Goldbach.ExceptionFourSeventhsCountingBridge

-- 拆题：把主弧补集上的四阶矩估计按分母大小二分，并固定一个允许的分母指数。
-- 取 theta = 449 千分之一（位于九分之四与二十分之九之间），再用更大的二十分之九弧集切开补集。
-- 前提一：补集中被二十分之九弧覆盖的中间段，其四阶矩满足平方根级估计。
-- 前提二：补集中落在二十分之九弧之外的远段，满足同样的估计。
-- 两段不交、覆盖整个补集；积分可加，两个常数相加即得原命题。

theorem Conjectures.Cuts.Cut1e31a5528d9a903ea7823653
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, intervalIntegral (((x2 (449 / 1000 : ℝ) x6)ᶜ ∩ x2 (9 / 20 : ℝ) x6).indicator fun (x8 : ℝ) => ‖x1 x6 x8‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ))
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, intervalIntegral (((x2 (449 / 1000 : ℝ) x6)ᶜ \ x2 (9 / 20 : ℝ) x6).indicator fun (x8 : ℝ) => ‖x1 x6 x8‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x3 : ℝ), (4 / 9 : ℝ) < x3 ∧ x3 < (9 / 20 : ℝ) ∧ ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, intervalIntegral ((x2 x3 x6)ᶜ.indicator fun (x8 : ℝ) => ‖x1 x6 x8‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) := by
  intro x1 x2
  obtain ⟨C₁, hC₁, N₁, k₁⟩ := h₁
  obtain ⟨C₂, hC₂, N₂, k₂⟩ := h₂
  refine ⟨449 / 1000, by norm_num, by norm_num, C₁ + C₂, by linarith, max N₁ N₂, ?_⟩
  intro n hn
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have b₁ := k₁ n a₁
  have b₂ := k₂ n a₂
  have hx1 : Continuous (fun t : ℝ => x1 n t) := by
    simp only [x1]
    refine continuous_finsetSum _ ?_
    intro p hp
    exact Continuous.mul continuous_const ((map_continuous (fourier p)).comp (AddCircle.continuous_mk' _))
  have hcont : Continuous (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ)) := by
    exact (hx1.norm).pow 4
  have cutAdd : ∀ (P R : Set ℝ), MeasurableSet P → MeasurableSet R → Disjoint P R →
      (intervalIntegral ((P ∪ R).indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ))) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume) =
        (intervalIntegral (P.indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ))) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume) +
        (intervalIntegral (R.indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ))) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume) := by
    intro P R hP hR hd
    have hi : ∀ D : Set ℝ, MeasurableSet D →
        IntervalIntegrable (D.indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ))) MeasureTheory.MeasureSpace.volume 0 1 := by
      intro D hD
      have h0 := hcont.intervalIntegrable (μ := MeasureTheory.MeasureSpace.volume) 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
      exact h0.indicator hD
    have hfun : (P ∪ R).indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ))
        = fun t => P.indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ)) t + R.indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ)) t := by
      funext t
      rw [Set.indicator_union_of_disjoint hd]
    rw [hfun, intervalIntegral.integral_add (hi P hP) (hi R hR)]
  have mArc : ∀ (θ : ℝ) (m : ℕ), MeasurableSet (x2 θ m) := by
    intro θ m
    simp only [x2]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    by_cases h : (1 : ℕ) ≤ q ∧ (q : ℝ) ≤ (m : ℝ) ^ θ ∧ a.natAbs.Coprime q
    · rw [if_pos h]
      exact measurableSet_Icc
    · rw [if_neg h]
      exact MeasurableSet.empty
  have mA : MeasurableSet (x2 (449 / 1000 : ℝ) n) := mArc _ _
  have mB : MeasurableSet (x2 (9 / 20 : ℝ) n) := mArc _ _
  have mP : MeasurableSet ((x2 (449 / 1000 : ℝ) n)ᶜ ∩ x2 (9 / 20 : ℝ) n) := (mA.compl).inter mB
  have mR : MeasurableSet ((x2 (449 / 1000 : ℝ) n)ᶜ \ x2 (9 / 20 : ℝ) n) := (mA.compl).diff mB
  have d1 : Disjoint ((x2 (449 / 1000 : ℝ) n)ᶜ ∩ x2 (9 / 20 : ℝ) n) ((x2 (449 / 1000 : ℝ) n)ᶜ \ x2 (9 / 20 : ℝ) n) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact ht'.2 ht.2
  have key : (intervalIntegral (((x2 (449 / 1000 : ℝ) n)ᶜ).indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ))) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume) =
      (intervalIntegral (((x2 (449 / 1000 : ℝ) n)ᶜ ∩ x2 (9 / 20 : ℝ) n).indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ))) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume) +
      (intervalIntegral (((x2 (449 / 1000 : ℝ) n)ᶜ \ x2 (9 / 20 : ℝ) n).indicator (fun t : ℝ => ‖x1 n t‖ ^ (4 : ℕ))) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume) := by
    conv_lhs => rw [show (x2 (449 / 1000 : ℝ) n)ᶜ = ((x2 (449 / 1000 : ℝ) n)ᶜ ∩ x2 (9 / 20 : ℝ) n) ∪ ((x2 (449 / 1000 : ℝ) n)ᶜ \ x2 (9 / 20 : ℝ) n) from by rw [Set.inter_union_sdiff]]
    exact cutAdd _ _ mP mR d1
  linarith [key, b₁, b₂]
