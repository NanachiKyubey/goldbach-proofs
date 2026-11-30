import Mathlib

-- child 1 zh: 在 [10^13, 10^15] 上 ψ(x) − x 的单侧上界不超过 0.94√x。
-- child 1 en: On [10^13, 10^15] the one-sided upper bound for psi(x) − x stays at most 0.94 sqrt(x).
-- child 2 zh: 在 [10^13, 10^15] 上 x − ψ(x) 的单侧上界不超过 0.94√x。
-- child 2 en: On [10^13, 10^15] the one-sided upper bound for x − psi(x) stays at most 0.94 sqrt(x).

theorem Conjectures.Cuts.Cutfdc244ebb6a623748607c810
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h13 h15
  rw [abs_le]
  constructor
  · linarith [h₂ x1 h13 h15]
  · exact h₁ x1 h13 h15
