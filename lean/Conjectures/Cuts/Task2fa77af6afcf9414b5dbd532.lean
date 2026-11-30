import Conjectures.Cuts.Task62a7d6af88024a3646d5edd4

theorem Conjectures.Cuts.Task2fa77af6afcf9414b5dbd532 : (∀ (x1 : ℕ), (10 : ℕ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (10 : ℕ) → x1 = (10 : ℕ) ^ (9 : ℕ) ∨ IsPrimePow x1 → Chebyshev.psi ↑x1 ≤ ↑x1 + 0.94 * √↑x1) := by
  intro n h1 h2 _
  have h := Conjectures.Cuts.Task62a7d6af88024a3646d5edd4 (n : ℝ) (by exact_mod_cast h1) (by exact_mod_cast h2)
  linarith
