import Mathlib

-- child 1 zh: 普通哥德巴赫例外：H ≥ √X 且 H ≥ X^(7/120+ε) 时，[X−H, X] 中不能写成两素数之和的偶数至多 C·H/(1+log X)^A。这是长窗口上经典的例外集估计，也包含在 Grimmelt 定理（arXiv:1910.05187）之内。
-- child 1 en: Plain Goldbach exceptions: for H ≥ √X and H ≥ X^(7/120+ε) the even numbers in [X−H, X] that are not a sum of two primes number at most C·H/(1+log X)^A. This is the classical long-window exceptional-set estimate, also contained in Grimmelt's theorem (arXiv:1910.05187).
-- child 2 zh: 移位条件的新增损失：同一范围内，是两素数之和、但没有任何表示 p + q 使 q + 6 也是素数的偶数，至多 C·H/(1+log X)^A。这一段承载 q 与 q+6 同为素数这一额外约束的全部内容。
-- child 2 en: The extra loss from the shift: in the same range, the even numbers that are sums of two primes but have no representation p + q with q + 6 prime number at most C·H/(1+log X)^A. This part carries all content of the extra condition that q and q+6 are both prime.

theorem Conjectures.Cuts.Cute86cde09e186d0d3b4964c0f
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ (0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ Nat.Prime (x12 - x13 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ Nat.Prime (x12 - x13 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro ε hε A
  obtain ⟨C₁, hC₁, T₁, k₁⟩ := h₁ ε hε A
  obtain ⟨C₂, hC₂, T₂, k₂⟩ := h₂ ε hε A
  refine ⟨C₁ + C₂, by positivity, max T₁ T₂, fun X H hX hHX hlo hhi => ?_⟩
  have b₁ := k₁ X H (le_trans (le_max_left _ _) hX) hHX hlo hhi
  have b₂ := k₂ X H (le_trans (le_max_right _ _) hX) hHX hlo hhi
  have hsub : {x12 ∈ Finset.Icc (X - H) X | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ Nat.Prime (x12 - x13 + (6 : ℕ))}.card}
      ⊆ {x12 ∈ Finset.Icc (X - H) X | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}
        ∪ {x12 ∈ Finset.Icc (X - H) X | Even x12 ∧ (0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ Nat.Prime (x12 - x13 + (6 : ℕ))}.card} := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hg : (0 : ℕ) < {x13 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (n - x13)}.card
    · exact Or.inr ⟨hn.1, hn.2.1, hg, hn.2.2⟩
    · exact Or.inl ⟨hn.1, hn.2.1, hg⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcR := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hcR
  have e : (C₁ + C₂) * (H : ℝ) / ((1 : ℝ) + Real.log (X : ℝ)) ^ A
      = C₁ * (H : ℝ) / ((1 : ℝ) + Real.log (X : ℝ)) ^ A
        + C₂ * (H : ℝ) / ((1 : ℝ) + Real.log (X : ℝ)) ^ A := by ring
  rw [e]
  linarith
