import Mathlib

set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Cut6c414e49e2af4f712ab7ee78
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x3 : ℝ), (4 / 9 : ℝ) < x3 ∧ x3 < (9 / 20 : ℝ) ∧ ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x2 x3 x6)ᶜ.indicator (fun (x9 : ℝ) => ‖x1 x6 x9‖ ^ (2 : ℕ) * ‖x1 x6 x9‖ ^ (2 : ℕ)) x8 ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ))
    (h₂ : ∀ a b : ℝ, (0 : ℝ) ≤ a → (0 : ℝ) ≤ b → Max.max (a - b) 0 ≤ a) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x3 : ℝ), (4 / 9 : ℝ) < x3 ∧ x3 < (9 / 20 : ℝ) ∧ ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x2 x3 x6)ᶜ.indicator (fun (x9 : ℝ) => ‖x1 x6 x9‖ ^ (2 : ℕ) * Max.max (‖x1 x6 x9‖ ^ (2 : ℕ) - (↑x6 : ℝ) ^ (3 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (99 : ℕ)) (0 : ℝ)) x8 ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) := by
  obtain ⟨x3, h3a, h3b, x4, h4, x5, h5⟩ := h₁
  have key : ∀ (s : Set ℝ) (f : ℝ → ℂ) (B : ℝ), (0 : ℝ) ≤ B → Continuous f → MeasurableSet s →
      (∫ x in (0 : ℝ)..(1 : ℝ), s.indicator (fun y : ℝ => ‖f y‖ ^ (2 : ℕ) * Max.max (‖f y‖ ^ (2 : ℕ) - B) (0 : ℝ)) x)
        ≤ (∫ x in (0 : ℝ)..(1 : ℝ), s.indicator (fun y : ℝ => ‖f y‖ ^ (2 : ℕ) * ‖f y‖ ^ (2 : ℕ)) x) := by
    intro s f B hB hf hs
    have hcont1 : Continuous (fun y : ℝ => ‖f y‖ ^ (2 : ℕ) * Max.max (‖f y‖ ^ (2 : ℕ) - B) (0 : ℝ)) := by
      fun_prop
    have hcont2 : Continuous (fun y : ℝ => ‖f y‖ ^ (2 : ℕ) * ‖f y‖ ^ (2 : ℕ)) := by
      fun_prop
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact ⟨(hcont1.intervalIntegrable 0 1).1.indicator hs, (hcont1.intervalIntegrable 0 1).2.indicator hs⟩
    · exact ⟨(hcont2.intervalIntegrable 0 1).1.indicator hs, (hcont2.intervalIntegrable 0 1).2.indicator hs⟩
    · intro y hy
      by_cases hys : y ∈ s
      · rw [Set.indicator_of_mem hys, Set.indicator_of_mem hys]
        have ha : (0 : ℝ) ≤ ‖f y‖ ^ (2 : ℕ) := by positivity
        have hle := h₂ (‖f y‖ ^ (2 : ℕ)) B ha hB
        exact mul_le_mul_of_nonneg_left hle ha
      · rw [Set.indicator_of_notMem hys, Set.indicator_of_notMem hys]
  refine ⟨x3, h3a, h3b, x4, h4, max x5 2, ?_⟩
  intro x6 hx6
  have h5x := h5 x6 (le_trans (le_max_left x5 2) hx6)
  refine le_trans ?_ h5x
  have hx6ge2 : (2 : ℕ) ≤ x6 := le_trans (le_max_right x5 2) hx6
  have hB : (0 : ℝ) ≤ (↑x6 : ℝ) ^ (3 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (99 : ℕ) := by
    have hx2 : (2 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6ge2
    have hlog : 0 ≤ Real.log (x6 : ℝ) := Real.log_nonneg (by linarith)
    positivity
  exact key _ _ _ hB (by fun_prop) (by measurability)
