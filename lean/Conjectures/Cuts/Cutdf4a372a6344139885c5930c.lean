import Mathlib

-- child 1 zh: 只对阈值参数 x7 不超过 1 的情形证明同样的均方偏差上界。
-- child 1 en: The same mean-square deviation bound, restricted to threshold parameter x7 at most 1.
-- child 2 zh: 只对阈值参数 x7 大于 1 的情形证明同样的均方偏差上界。
-- child 2 en: The same mean-square deviation bound, restricted to threshold parameter x7 greater than 1.

theorem Conjectures.Cuts.Cutdf4a372a6344139885c5930c
  (h₁ : by
    classical
    exact have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 → x7 ≤ (1 : ℝ) →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x17 ∈ x16, ((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17) - x6) ^ (2 : ℕ) ≤ x7 * (↑x16.card : ℝ))
  (h₂ : by
    classical
    exact have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 → (1 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x17 ∈ x16, ((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17) - x6) ^ (2 : ℕ) ≤ x7 * (↑x16.card : ℝ)) :
  (by
    classical
    exact have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x17 ∈ x16, ((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17) - x6) ^ (2 : ℕ) ≤ x7 * (↑x16.card : ℝ)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x7 hx7
  by_cases h : x7 ≤ 1
  · exact h₁ x7 hx7 h
  · exact h₂ x7 hx7 (by linarith)
