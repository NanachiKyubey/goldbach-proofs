import Mathlib

-- child 1 zh: 高对数段（log x ≥ 3000，x > 10^9）上，θ 误差的上侧显式界成立。
-- child 1 en: The upper-side explicit theta error bound holds on the high log-height range, log x >= 3000 and x > 10^9.
-- child 2 zh: 同一高对数段上，θ 误差的下侧显式界成立。
-- child 2 en: The lower-side explicit theta error bound holds on the same high log-height range.

theorem Conjectures.Cuts.Cut8b11023536624b923513aecd
    (h1 : ∀ (x1 : ℝ), x1 > (2 : ℝ) → (3000 : ℝ) ≤ Real.log x1 → (10 : ℝ) ^ (9 : ℕ) < x1 → Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1)
    (h2 : ∀ (x1 : ℝ), x1 > (2 : ℝ) → (3000 : ℝ) ≤ Real.log x1 → (10 : ℝ) ^ (9 : ℕ) < x1 → x1 - Chebyshev.theta x1 ≤ 9e-7 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), x1 > (2 : ℝ) → (3000 : ℝ) ≤ Real.log x1 → (10 : ℝ) ^ (9 : ℕ) < x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) := by
  intro x1 hx hlog hbig
  have hu : Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1 := h1 x1 hx hlog hbig
  have hl : -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1 := by
    have hlow := h2 x1 hx hlog hbig
    linarith
  exact abs_le.mpr ⟨hl, hu⟩
