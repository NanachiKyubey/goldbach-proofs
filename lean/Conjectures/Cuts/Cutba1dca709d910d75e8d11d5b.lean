import Mathlib

-- child 1 zh: 下半段 1e9 到 3e9 的 psi 上侧误差界与冗余非负条件。
-- child 2 zh: 上半段 3e9 到 5e9 的同一上界。

theorem Conjectures.Cuts.Cutba1dca709d910d75e8d11d5b
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h1 h2
  by_cases h : x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h₁ x1 h1 h2 h
  · have hge : (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
