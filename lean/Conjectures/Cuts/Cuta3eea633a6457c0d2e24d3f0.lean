import Mathlib

-- child 1 zh: 小 B 段：Mangoldt 素数项指数和在 B = max(q, qN|e|) 不超过 N^(5/12) 时的逐点界；这一段对应 Maynard-Pandey-Radziwill 定理 1.1 已覆盖的尺度。
-- child 1 en: Small-B range: the pointwise bound for the prime part of the Mangoldt exponential sum when B = max(q, qN|e|) is at most N^(5/12); this is the scale covered by Maynard-Pandey-Radziwill Theorem 1.1.
-- child 2 zh: 大 B 段：同一逐点界在 B 大于 N^(5/12) 时成立；这是原定理尚未覆盖、需要新解析输入的部分。
-- child 2 en: Large-B range: the same pointwise bound for B strictly greater than N^(5/12); this range is not covered by the original theorem and needs new analytic input.

theorem Conjectures.Cuts.Cuta3eea633a6457c0d2e24d3f0 (h₁ : ∀ (η : ℝ), 0 < η → ∃ (N₀ : ℕ), ∀ (N q : ℕ), N₀ ≤ N → 2 ≤ N →
    ∀ (a : ℤ) (x : ℝ), 0 < q → q ^ 2 ≤ N → Nat.Coprime a.natAbs q →
      |x - (a : ℝ) / (q : ℝ)| ≤ (1 : ℝ) / ((q : ℝ) * √(N : ℝ)) →
      Max.max (q : ℝ) ((q : ℝ) * (N : ℝ) * |x - (a : ℝ) / (q : ℝ)|) ≤ (N : ℝ) ^ ((5 : ℝ) / 12) →
          (2 * ‖∑ m ∈ Finset.range N with Nat.Prime m, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) m) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑m : ℝ) * x) : ℂ) * Complex.I)‖ ≤ (N : ℝ) ^ η * (N : ℝ) / √(Max.max (q : ℝ) ((q : ℝ) * (N : ℝ) * |x - (a : ℝ) / (q : ℝ)|))))
    (h₂ : ∀ (η : ℝ), 0 < η → ∃ (N₀ : ℕ), ∀ (N q : ℕ), N₀ ≤ N → 2 ≤ N →
    ∀ (a : ℤ) (x : ℝ), 0 < q → q ^ 2 ≤ N → Nat.Coprime a.natAbs q →
      |x - (a : ℝ) / (q : ℝ)| ≤ (1 : ℝ) / ((q : ℝ) * √(N : ℝ)) →
      (N : ℝ) ^ ((5 : ℝ) / 12) < Max.max (q : ℝ) ((q : ℝ) * (N : ℝ) * |x - (a : ℝ) / (q : ℝ)|) →
          (2 * ‖∑ m ∈ Finset.range N with Nat.Prime m, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) m) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑m : ℝ) * x) : ℂ) * Complex.I)‖ ≤ (N : ℝ) ^ η * (N : ℝ) / √(Max.max (q : ℝ) ((q : ℝ) * (N : ℝ) * |x - (a : ℝ) / (q : ℝ)|)))) : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x9 : ℤ) (x10 : ℝ),               (0 : ℕ) < x6 →                 x6 ^ (2 : ℕ) ≤ x5 →                   x9.natAbs.Coprime x6 →                     have x14 : ℝ := |x10 - (↑x9 : ℝ) / (↑x6 : ℝ)|;                     x14 ≤ (1 : ℝ) / ((↑x6 : ℝ) * √(↑x5 : ℝ)) →                       have x16 : ℝ := Max.max (↑x6 : ℝ) ((↑x6 : ℝ) * (↑x5 : ℝ) * x14);                       (2 : ℝ) * ‖x1 x5 x10‖ ≤ (↑x5 : ℝ) ^ x2 * (↑x5 : ℝ) / √x16) := by
  intro x1 x2 hx2
  obtain ⟨N₁, hN₁⟩ := h₁ x2 hx2
  obtain ⟨N₂, hN₂⟩ := h₂ x2 hx2
  refine ⟨max N₁ N₂, ?_⟩
  intro x5 x6 hN h2 x9 x10 hq hqN ha x14 hx14 x16
  by_cases hcase : x16 ≤ (x5 : ℝ) ^ ((5 : ℝ) / 12)
  · exact hN₁ x5 x6 (le_trans (le_max_left N₁ N₂) hN) h2 x9 x10 hq hqN ha hx14 hcase
  · exact hN₂ x5 x6 (le_trans (le_max_right N₁ N₂) hN) h2 x9 x10 hq hqN ha hx14 (not_le.mp hcase)
