import Mathlib

-- child 1 zh: 同一命题，但内部阈值变量 x4 限制为偶数。
-- child 1 en: The same proposition with the inner variable x4 restricted to even values.
-- child 2 zh: 同一命题，但内部阈值变量 x4 限制为奇数。
-- child 2 en: The same proposition with the inner variable x4 restricted to odd values.
-- child 3 zh: 廉价的实指对数比较：exp 100 小于 x 蕴含 100 小于 log x。
-- child 3 en: A cheap real exponential-versus-logarithm comparison.
-- child 4 zh: 廉价的自然数对数幂比较：x1 的 x2 次幂不超过 x3 蕴含对数幂不等式。
-- child 4 en: A cheap natural-number log-power comparison.

theorem Conjectures.Cuts.Cut56cb8512660cc5540d0909c9
    (h₁ : ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 → Even x4 →           have x6 : ℕ := (2 : ℕ) ^ x4;           have x7 : Finset ℕ := {x7 ∈ Finset.range (x6 + (1 : ℕ)) | x6 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x6};           have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);           have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ x7, ↑(ArithmeticFunction.vonMangoldt x10) * x8 (↑x10 * x9);           have x10 : ℕ := ⌊Real.log ↑x6 ^ (2 : ℕ)⌋₊;           have x11 : ℝ := Real.log ↑x6 ^ (2 : ℕ) / ↑x6;           have x12 : Set ℝ := ⋃ x12 ∈ Finset.Icc (1 : ℕ) x10, ⋃ x14 ∈ {x15 ∈ Finset.range (x12 + (1 : ℕ)) | x15.Coprime x12}, Set.Icc (↑x14 / ↑x12 - x11) (↑x14 / ↑x12 + x11);           |∫ (x13 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ x12ᶜ, (x9 x13 ^ (2 : ℕ) * x8 (-↑x6 * x13)).re| ≤ x1 * ↑x6)
    (h₂ : ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 → Odd x4 →           have x6 : ℕ := (2 : ℕ) ^ x4;           have x7 : Finset ℕ := {x7 ∈ Finset.range (x6 + (1 : ℕ)) | x6 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x6};           have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);           have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ x7, ↑(ArithmeticFunction.vonMangoldt x10) * x8 (↑x10 * x9);           have x10 : ℕ := ⌊Real.log ↑x6 ^ (2 : ℕ)⌋₊;           have x11 : ℝ := Real.log ↑x6 ^ (2 : ℕ) / ↑x6;           have x12 : Set ℝ := ⋃ x12 ∈ Finset.Icc (1 : ℕ) x10, ⋃ x14 ∈ {x15 ∈ Finset.range (x12 + (1 : ℕ)) | x15.Coprime x12}, Set.Icc (↑x14 / ↑x12 - x11) (↑x14 / ↑x12 + x11);           |∫ (x13 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ x12ᶜ, (x9 x13 ^ (2 : ℕ) * x8 (-↑x6 * x13)).re| ≤ x1 * ↑x6)
    (h₃ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (100 : ℝ) < Real.log x1)
    (h₄ : ∀ (x1 x2 x3 : ℕ), (2 : ℕ) ≤ x1 → (1 : ℕ) ≤ x2 → x1 ^ x2 ≤ x3 → (↑x2 : ℝ) * Real.log ↑x1 ≤ Real.log ↑x3) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           have x6 : ℕ := (2 : ℕ) ^ x4;           have x7 : Finset ℕ := {x7 ∈ Finset.range (x6 + (1 : ℕ)) | x6 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x6};           have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);           have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ x7, ↑(ArithmeticFunction.vonMangoldt x10) * x8 (↑x10 * x9);           have x10 : ℕ := ⌊Real.log ↑x6 ^ (2 : ℕ)⌋₊;           have x11 : ℝ := Real.log ↑x6 ^ (2 : ℕ) / ↑x6;           have x12 : Set ℝ := ⋃ x12 ∈ Finset.Icc (1 : ℕ) x10, ⋃ x14 ∈ {x15 ∈ Finset.range (x12 + (1 : ℕ)) | x15.Coprime x12}, Set.Icc (↑x14 / ↑x12 - x11) (↑x14 / ↑x12 + x11);           |∫ (x13 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ x12ᶜ, (x9 x13 ^ (2 : ℕ) * x8 (-↑x6 * x13)).re| ≤ x1 * ↑x6) := by
  intro x1 hx1
  obtain ⟨x3a, ha⟩ := h₁ x1 hx1
  obtain ⟨x3b, hb⟩ := h₂ x1 hx1
  refine ⟨max x3a x3b, ?_⟩
  intro x4 hx4
  have hx4a : x3a ≤ x4 := le_trans (le_max_left _ _) hx4
  have hx4b : x3b ≤ x4 := le_trans (le_max_right _ _) hx4
  by_cases he : Even x4
  · exact ha x4 hx4a he
  · exact hb x4 hx4b (Nat.not_even_iff_odd.mp he)
