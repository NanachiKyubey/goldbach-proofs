import Mathlib

-- child 1 zh: 只对窗口起点 x10 是 3 的倍数的情形证明同样的均方偏差上界。
-- child 1 en: The same mean-square deviation bound, restricted to window starts x10 divisible by 3.
-- child 2 zh: 只对窗口起点 x10 不是 3 的倍数的情形证明同样的均方偏差上界。
-- child 2 en: The same mean-square deviation bound, restricted to window starts x10 not divisible by 3.

theorem Conjectures.Cuts.Cuted2624726068aa571029cd5c
  (h₁ : by
    classical
    exact have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 → x10 % (3 : ℕ) = (0 : ℕ) →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x17 ∈ x16, ((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17) - x6) ^ (2 : ℕ) ≤ x7 * (↑x16.card : ℝ))
  (h₂ : by
    classical
    exact have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 → ¬ (x10 % (3 : ℕ) = (0 : ℕ)) →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x17 ∈ x16, ((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17) - x6) ^ (2 : ℕ) ≤ x7 * (↑x16.card : ℝ)) :
  (by
    classical
    exact have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x17 ∈ x16, ((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17) - x6) ^ (2 : ℕ) ≤ x7 * (↑x16.card : ℝ)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x7 hx7
  obtain ⟨x9₁, h₁'⟩ := h₁ x7 hx7
  obtain ⟨x9₂, h₂'⟩ := h₂ x7 hx7
  refine ⟨max x9₁ x9₂, ?_⟩
  intro x10 x11 hx9 hev hsq hle
  by_cases h : x10 % (3 : ℕ) = (0 : ℕ)
  · exact h₁' x10 x11 ((le_max_left x9₁ x9₂).trans hx9) h hev hsq hle
  · exact h₂' x10 x11 ((le_max_right x9₁ x9₂).trans hx9) h hev hsq hle
