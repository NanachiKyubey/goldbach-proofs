import Mathlib

-- child 1 zh: 普通哥德巴赫例外：X^(7/120+ε) ≤ H < √X 时，[X−H, X] 中不能写成两素数之和的偶数至多 C·H/(1+log X)^A。这是 Grimmelt 短区间例外集定理（arXiv:1910.05187）在 √X 以下的部分，与剩余类无关。
-- child 1 en: Plain Goldbach exceptions: for X^(7/120+ε) ≤ H < √X the even numbers in [X−H, X] that are not a sum of two primes number at most C·H/(1+log X)^A. This is Grimmelt's short-interval exceptional-set theorem (arXiv:1910.05187) below √X, with no residue condition.
-- child 2 zh: 指定剩余类的新增损失：同一范围内，对 d ≤ (1+log X)^k 与互素的 a、b，满足 n ≡ a+b (mod d)、是两素数之和、但没有 p ≡ a、n−p ≡ b (mod d) 表示的偶数至多 C·H/(1+log X)^A。这一段承载剩余类约束的全部内容。
-- child 2 en: The extra loss from the residue classes: in the same range, for d ≤ (1+log X)^k and coprime a, b, the even numbers n ≡ a+b (mod d) that are sums of two primes but have no representation with p ≡ a and n−p ≡ b (mod d) number at most C·H/(1+log X)^A. This part carries all content of the residue constraint.

theorem Conjectures.Cuts.Cutef582738519efcf51156f0f1
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3)
    (h₂ : ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ (0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23)}.card ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) :
    (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro k ε hε A
  obtain ⟨C₁, hC₁, T₁, k₁⟩ := h₁ ε hε A
  obtain ⟨C₂, hC₂, T₂, k₂⟩ := h₂ k ε hε A
  refine ⟨C₁ + C₂, by positivity, max T₁ T₂, fun X H hX hHX hlo a b d hd hdk ha hb hca hcb hhi => ?_⟩
  have b₁ := k₁ X H (le_trans (le_max_left _ _) hX) hHX hlo hhi
  have b₂ := k₂ X H (le_trans (le_max_right _ _) hX) hHX hlo a b d hd hdk ha hb hca hcb hhi
  refine le_trans ?_ (le_trans (add_le_add b₁ b₂) (le_of_eq (by ring)))
  norm_cast
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro n hn
  rw [Finset.mem_filter] at hn
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases hg : (0 : ℕ) < {x23 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (n - x23)}.card
  · exact Or.inr ⟨hn.1, hn.2.1, hn.2.2.1, hg, hn.2.2.2⟩
  · exact Or.inl ⟨hn.1, hn.2.1, hg⟩
