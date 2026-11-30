import Mathlib

-- child 1 zh: 下段 x6 不超过一百万。
-- child 1 en: Lower segment up to one million.
-- child 2 zh: 上段 x6 超过一百万。
-- child 2 en: Upper segment above one million.

theorem Conjectures.Cuts.Cutee4cb301f89affac4ee921c3
    (h1 : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∀ (x3 : ℝ), (4 / 9 : ℝ) < x3 → x3 < (9 / 20 : ℝ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, x6 ≤ (1000000 : ℕ) → ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x2 x3 x6)ᶜ.indicator (fun (x9 : ℝ) => ‖x1 x6 x9‖ ^ (2 : ℕ) * Max.max (‖x1 x6 x9‖ ^ (2 : ℕ) - (↑x6 : ℝ) ^ (3 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (99 : ℕ)) (0 : ℝ)) x8 ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ))
    (h2 : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∀ (x3 : ℝ), (4 / 9 : ℝ) < x3 → x3 < (9 / 20 : ℝ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, (1000000 : ℕ) < x6 → ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x2 x3 x6)ᶜ.indicator (fun (x9 : ℝ) => ‖x1 x6 x9‖ ^ (2 : ℕ) * Max.max (‖x1 x6 x9‖ ^ (2 : ℕ) - (↑x6 : ℝ) ^ (3 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (99 : ℕ)) (0 : ℝ)) x8 ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x3 : ℝ), (4 / 9 : ℝ) < x3 ∧ x3 < (9 / 20 : ℝ) ∧ ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x2 x3 x6)ᶜ.indicator (fun (x9 : ℝ) => ‖x1 x6 x9‖ ^ (2 : ℕ) * Max.max (‖x1 x6 x9‖ ^ (2 : ℕ) - (↑x6 : ℝ) ^ (3 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (99 : ℕ)) (0 : ℝ)) x8 ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) := by
  intro _ _
  dsimp only at h1 h2
  have hx1 : (4 / 9 : ℝ) < (89 / 200 : ℝ) := by norm_num
  have hx2 : (89 / 200 : ℝ) < (9 / 20 : ℝ) := by norm_num
  obtain ⟨n1, hb1⟩ := h1 (89 / 200) hx1 hx2 (1 : ℝ) zero_lt_one
  obtain ⟨n2, hb2⟩ := h2 (89 / 200) hx1 hx2 (1 : ℝ) zero_lt_one
  refine ⟨89 / 200, hx1, hx2, 1, zero_lt_one, max n1 n2, ?_⟩
  intro x6 hx6
  by_cases h : x6 ≤ (1000000 : ℕ)
  · exact hb1 x6 (le_trans (le_max_left n1 n2) hx6) h
  · exact hb2 x6 (le_trans (le_max_right n1 n2) hx6) (by omega)
