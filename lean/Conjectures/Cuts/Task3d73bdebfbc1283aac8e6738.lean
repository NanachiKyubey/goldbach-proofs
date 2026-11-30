import Mathlib

theorem Conjectures.Cuts.Task3d73bdebfbc1283aac8e6738 : (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 → x4 + x5 ≤ (x4 * x5 * (x4 + x5)).primeFactors.prod id ^ (2 : ℕ) → ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1) := by
  refine ⟨2, 1, by norm_num, by norm_num, 0, fun a b _ _ _ _ _ hsq => ?_⟩
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul]
  exact_mod_cast hsq
