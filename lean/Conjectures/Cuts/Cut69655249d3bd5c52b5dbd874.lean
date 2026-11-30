import Mathlib

-- child 1 zh: 在 RH 与 10^13 ≤ x ≤ 10^19 的有限尺度段证明单对数切比雪夫二阶矩估计。
-- child 1 en: Under RH prove the single-logarithm Chebyshev second-moment estimate on the finite scale band.
-- child 2 zh: 在 RH 与 10^19 ≤ x 的尾段证明同一二阶矩估计。
-- child 2 en: Under RH prove the same second-moment estimate on the scale tail.

theorem Conjectures.Cuts.Cut69655249d3bd5c52b5dbd874
    (hMid : RiemannHypothesis → ∀ (x δ : ℝ), (10 : ℝ) ^ 13 ≤ x → x ≤ (10 : ℝ) ^ 19 →
      0 < δ → δ ≤ 1 / (10 : ℝ) ^ 13 → 1 < δ * x →
        (∫ t in (1 : ℝ)..x, (Chebyshev.theta ((1 + δ) * t) - Chebyshev.theta t - δ * t) ^ 2) ≤
          (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ 2)
    (hTail : RiemannHypothesis → ∀ (x δ : ℝ), (10 : ℝ) ^ 13 ≤ x → (10 : ℝ) ^ 19 ≤ x →
      0 < δ → δ ≤ 1 / (10 : ℝ) ^ 13 → 1 < δ * x →
        (∫ t in (1 : ℝ)..x, (Chebyshev.theta ((1 + δ) * t) - Chebyshev.theta t - δ * t) ^ 2) ≤
          (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ 2) :
    RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ) := by
  intro hRH x δ hx hδ hδbound hδx
  by_cases hx19 : x ≤ (10 : ℝ) ^ 19
  · exact hMid hRH x δ hx hx19 hδ hδbound hδx
  · exact hTail hRH x δ hx (le_of_not_ge hx19) hδ hδbound hδx
