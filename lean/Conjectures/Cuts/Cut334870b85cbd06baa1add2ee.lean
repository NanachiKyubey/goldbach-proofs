import Mathlib

-- child 1 zh: 同一结论，仅限 x2 ≤ (1000000 : ℕ) 的分支。
-- child 1 en: The same bound restricted to the branch x2 <= (1000000 : ℕ).
-- child 2 zh: 同一结论，仅限 x2 > (1000000 : ℕ) 的分支。
-- child 2 en: The same bound restricted to the branch x2 > (1000000 : ℕ).

theorem Conjectures.Cuts.Cut334870b85cbd06baa1add2ee
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → x2 ≤ (1000000 : ℕ) → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4))
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → (1000000 : ℕ) < x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4)) := by
  dsimp only
  dsimp only at h₁ h₂
  intro x2 hx2
  by_cases hle : x2 ≤ (1000000 : ℕ)
  · exact h₁ x2 hx2 hle
  · exact h₂ x2 hx2 (not_le.mp hle)
