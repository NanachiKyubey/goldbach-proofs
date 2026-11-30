import Mathlib

-- child 1 zh: 初等对数桥接：一加 n 的对数不超过 Frey 二次型十六倍的对数的一半。
-- child 1 en: Elementary logarithmic bridge: the log of one plus n is at most half the log of sixteen times the Frey quadratic form.
-- child 2 zh: 核心上界：在 a 等于一的测试构型与两条平方整除增长条件下，Frey 二次型高度由根基对数控制。
-- child 2 en: Core bound: in the test configuration with a equal to one and under the two square-divisibility growth conditions, the Frey quadratic height is controlled by the radical logarithm.

theorem Conjectures.Cuts.Cut47aabc23e85d6390c79e8235
    (h₁ : ∀ (n : ℕ), (0 : ℕ) < n →
      Real.log ((1 : ℝ) + (n : ℝ)) ≤
        Real.log ((16 : ℝ) * ((1 : ℝ) + (n : ℝ) + (n : ℝ) ^ (2 : ℕ))) / (2 : ℝ))
    (h₂ : ∃ (K : ℝ), ∀ (b : ℕ), (0 : ℕ) < b →
      (∃ (t : ℕ), t ^ (2 : ℕ) ∣ (1 : ℕ) + b ∧ ((1 : ℕ) + b) ^ (7 : ℕ) < t ^ (30 : ℕ)) →
      (∃ (u : ℕ), u ^ (2 : ℕ) ∣ Max.max (1 : ℕ) b ∧ Max.max (1 : ℕ) b ^ (7 : ℕ) < u ^ (30 : ℕ)) →
      Real.log ((16 : ℝ) * ((1 : ℝ) + (b : ℝ) + (b : ℝ) ^ (2 : ℕ))) / (2 : ℝ) ≤
        (15 / 8 : ℝ) * Real.log ↑(((1 : ℕ) * b * ((1 : ℕ) + b)).primeFactors.prod id) + K) :
    (∃ (x1 : ℝ), ∀ (x2 : ℕ), (0 : ℕ) < x2 → (∃ (x4 : ℕ), x4 ^ (2 : ℕ) ∣ (1 : ℕ) + x2 ∧ ((1 : ℕ) + x2) ^ (7 : ℕ) < x4 ^ (30 : ℕ)) → (∃ (x5 : ℕ), x5 ^ (2 : ℕ) ∣ Max.max (1 : ℕ) x2 ∧ Max.max (1 : ℕ) x2 ^ (7 : ℕ) < x5 ^ (30 : ℕ)) → Real.log ((1 : ℝ) + ↑x2) ≤ (15 / 8 : ℝ) * Real.log ↑(((1 : ℕ) * x2 * ((1 : ℕ) + x2)).primeFactors.prod id) + x1) := by
  obtain ⟨K, hK⟩ := h₂
  refine ⟨K, ?_⟩
  intro x2 hx2 hx4 hx5
  exact (h₁ x2 hx2).trans (hK x2 hx2 hx4 hx5)
