import Mathlib

-- child 1 zh: 小 ε 段 (ε ≤ 1) 上，主弧补集积分的单侧下界成立。
-- child 1 en: On the small-epsilon range (eps <= 1) the one-sided lower bound holds.
-- child 2 zh: 大 ε 段 (ε > 1) 上，同一下界成立。
-- child 2 en: On the large-epsilon range (eps > 1) the same bound holds.
theorem Conjectures.Cuts.Cuta52ee609b6cb90a065a79c48
    (h₁ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 → x6 ≤ (1 : ℝ) →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8,         have x11 : ℕ := (2 : ℕ) ^ x9;         -(x6 * ↑x11) ≤ (intervalIntegral ((x4 x11)ᶜ.indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re)
    (h₂ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 → ¬ x6 ≤ (1 : ℝ) →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8,         have x11 : ℕ := (2 : ℕ) ^ x9;         -(x6 * ↑x11) ≤ (intervalIntegral ((x4 x11)ᶜ.indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re)
    : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8,         have x11 : ℕ := (2 : ℕ) ^ x9;         -(x6 * ↑x11) ≤ (intervalIntegral ((x4 x11)ᶜ.indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re) := by
  dsimp only
  intro eps heps
  by_cases hcut : eps ≤ 1
  · exact h₁ eps heps hcut
  · exact h₂ eps heps hcut

