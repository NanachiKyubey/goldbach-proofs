import Mathlib

-- child 1 zh: 只对不超过一的容差 x7 给出同样的渐近密度结论。
-- child 1 en: The same asymptotic density statement, restricted to tolerances x7 at most one.
-- child 2 zh: 只对大于一的容差 x7 给出同样的渐近密度结论。
-- child 2 en: The same asymptotic density statement, restricted to tolerances x7 above one.

theorem Conjectures.Cuts.Cut5c5a0bb991ad09584a47aadb
  (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ), (0 : ℝ) < x7 → x7 ≤ (1 : ℝ) → ∃ (x9 : ℕ), ∀ x10 ≥ x9, x10 % (4 : ℕ) = (2 : ℕ) → |(↑(x4 x10 (x5 x10)) : ℝ) / x3 x10 (x5 x10) - x6| ≤ x7)
  (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ), (0 : ℝ) < x7 → ¬ (x7 ≤ (1 : ℝ)) → ∃ (x9 : ℕ), ∀ x10 ≥ x9, x10 % (4 : ℕ) = (2 : ℕ) → |(↑(x4 x10 (x5 x10)) : ℝ) / x3 x10 (x5 x10) - x6| ≤ x7) :
  (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ x10 ≥ x9, x10 % (4 : ℕ) = (2 : ℕ) → |(↑(x4 x10 (x5 x10)) : ℝ) / x3 x10 (x5 x10) - x6| ≤ x7) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x7 hx7
  by_cases h : x7 ≤ (1 : ℝ)
  · exact h₁ x7 hx7 h
  · exact h₂ x7 hx7 h
