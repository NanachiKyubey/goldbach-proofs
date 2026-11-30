import Mathlib

-- child 1 zh: 零表示的例外：在同一短窗条件下（X^(7/120+ε) ≤ H 且 H·(1+log X)^(A+1) < √X），[X−H, X] 中不能写成两素数之和的偶数至多 C·H/(1+log X)^A。这一段落在 Grimmelt 短区间例外集定理（arXiv:1910.05187）的范围内。
-- child 1 en: Exceptions with no representation: under the same short-window conditions (X^(7/120+ε) ≤ H and H·(1+log X)^(A+1) < √X), the even numbers in [X−H, X] that are not a sum of two primes number at most C·H/(1+log X)^A. This lies within the range of Grimmelt's short-interval exceptional-set theorem (arXiv:1910.05187).
-- child 2 zh: 中央表示偏少的新增损失：同一范围内，是两素数之和、但中央表示数 r(n)（两素数都在 [n/3, 2n/3]）小于 8^⌊log₁₆ n⌋ 的偶数至多 C·H/(1+log X)^A。这一段承载表示数下界的全部内容。
-- child 2 en: The extra loss from too few central representations: in the same range, the even numbers that are sums of two primes but whose central count r(n) (both primes in [n/3, 2n/3]) is below 8^⌊log₁₆ n⌋ number at most C·H/(1+log X)^A. This part carries all content of the lower bound on the count.

theorem Conjectures.Cuts.Cut59e15ab7ff89e20244401756
    (h₁ : ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + (1 : ℕ)) < (↑x7.sqrt : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4)
    (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2) ∧ x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1}.card; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + (1 : ℕ)) < (↑x7.sqrt : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ (0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card ∧ x1 x13 < (8 : ℕ) ^ Nat.log (16 : ℕ) x13}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2) ∧ x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1}.card; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + (1 : ℕ)) < (↑x7.sqrt : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ x1 x13 < (8 : ℕ) ^ Nat.log (16 : ℕ) x13}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  dsimp only at h₂ ⊢
  intro ε hε A
  obtain ⟨C₁, hC₁, T₁, k₁⟩ := h₁ ε hε A
  obtain ⟨C₂, hC₂, T₂, k₂⟩ := h₂ ε hε A
  refine ⟨C₁ + C₂, by positivity, max T₁ T₂, fun X H hX hHX hlo hhi => ?_⟩
  have b₁ := k₁ X H (le_trans (le_max_left _ _) hX) hHX hlo hhi
  have b₂ := k₂ X H (le_trans (le_max_right _ _) hX) hHX hlo hhi
  refine le_trans ?_ (le_trans (add_le_add b₁ b₂) (le_of_eq (by ring)))
  norm_cast
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro n hn
  rw [Finset.mem_filter] at hn
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases hg : (0 : ℕ) < {x14 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (n - x14)}.card
  · exact Or.inr ⟨hn.1, hn.2.1, hg, hn.2.2⟩
  · exact Or.inl ⟨hn.1, hn.2.1, hg⟩
