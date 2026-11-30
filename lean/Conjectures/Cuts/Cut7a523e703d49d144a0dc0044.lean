import Mathlib

-- child 1 zh: 冻结窗口在上段 10^20 < n 上的单侧实部下界。
-- child 1 en: One-sided real-part floor on the frozen window restricted to n > 10^20.
-- child 2 zh: 冻结窗口在下段 n ≤ 10^20 上的单侧实部下界。
-- child 2 en: Same floor on the frozen window restricted to n ≤ 10^20.
theorem Conjectures.Cuts.Cut7a523e703d49d144a0dc0044
    (h₁ : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x4 →
      (10 : ℕ) ^ (20 : ℕ) < x4 → -(9 / 5 : ℝ) * ↑x4 ≤ (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x9 ^ (2 : ℕ) * x1 (-↑x4 * x9)).re))
    (h₂ : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x4 →
      x4 ≤ (10 : ℕ) ^ (20 : ℕ) → -(9 / 5 : ℝ) * ↑x4 ≤ (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x9 ^ (2 : ℕ) * x1 (-↑x4 * x9)).re)) : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x4 → -(9 / 5 : ℝ) * ↑x4 ≤ (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x9 ^ (2 : ℕ) * x1 (-↑x4 * x9)).re) := by
  exact fun x4 hbig hdiv hexp h19 =>
    if hle : x4 ≤ (10 : ℕ) ^ (20 : ℕ) then
      h₂ x4 hbig hdiv hexp h19 hle
    else
      h₁ x4 hbig hdiv hexp h19 (lt_of_not_ge hle)
