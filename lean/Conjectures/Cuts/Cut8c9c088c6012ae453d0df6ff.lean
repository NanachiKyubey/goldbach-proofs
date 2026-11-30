import Mathlib

-- child 1 zh: 下半段 10^8 到 3e8 的 psi 上界，附冗余非负条件。
-- child 2 zh: 上半段 3e8 到 5e8 的同一上界。

theorem Conjectures.Cuts.Cut8c9c088c6012ae453d0df6ff
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → (0 : ℝ) ≤ x1 → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → (0 : ℝ) ≤ x1 → (3 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → (0 : ℝ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h1 h2 h3
  by_cases h : x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (8 : ℕ)
  · exact h₁ x1 h1 h2 h3 h
  · have hge : (3 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 h3 hge
