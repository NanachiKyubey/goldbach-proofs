import Mathlib

-- child 1 zh: Grimmelt 已知范围：X^(7/120+ε) ≤ H < √X 时，[X−H, X] 中非哥德巴赫偶数的个数至多 C·H/(1+log X)^A。这是 arXiv:1910.05187 的短区间例外集定理在 √X 以下的部分。
-- child 1 en: Grimmelt range: for X^(7/120+ε) ≤ H < √X the non-Goldbach even numbers in [X−H, X] number at most C·H/(1+log X)^A. This is the short-interval exceptional-set theorem of arXiv:1910.05187 below √X.
-- child 2 zh: 真正的新范围：X^(1/18+ε) ≤ H < X^(7/120+ε) 时的同一对数幂节省。把门槛从 7/120 降到 1/18 的全部新内容都在这一段。
-- child 2 en: The genuinely new range: the same log-power saving for X^(1/18+ε) ≤ H < X^(7/120+ε). All new content of lowering the exponent from 7/120 to 1/18 sits here.

theorem Conjectures.Cuts.Cutf474e4f7c88601b4ead47c0d
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro ε hε A
  obtain ⟨C₁, hC₁, T₁, k₁⟩ := h₁ ε hε A
  obtain ⟨C₂, hC₂, T₂, k₂⟩ := h₂ ε hε A
  refine ⟨C₁ + C₂, by positivity, max T₁ T₂, fun X H hX hHX hlo hhi => ?_⟩
  have hD : (0 : ℝ) < ((1 : ℝ) + Real.log (X : ℝ)) ^ A := by
    have : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
    positivity
  have hH : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hq₁ : C₁ * (H : ℝ) / ((1 : ℝ) + Real.log (X : ℝ)) ^ A
      ≤ (C₁ + C₂) * (H : ℝ) / ((1 : ℝ) + Real.log (X : ℝ)) ^ A := by
    apply div_le_div_of_nonneg_right _ hD.le
    nlinarith
  have hq₂ : C₂ * (H : ℝ) / ((1 : ℝ) + Real.log (X : ℝ)) ^ A
      ≤ (C₁ + C₂) * (H : ℝ) / ((1 : ℝ) + Real.log (X : ℝ)) ^ A := by
    apply div_le_div_of_nonneg_right _ hD.le
    nlinarith
  by_cases hg : (X : ℝ) ^ ((7 / 120 : ℝ) + ε) ≤ (H : ℝ)
  · exact (k₁ X H (le_trans (le_max_left _ _) hX) hHX hg hhi).trans hq₁
  · exact (k₂ X H (le_trans (le_max_right _ _) hX) hHX hlo (lt_of_not_ge hg)).trans hq₂
