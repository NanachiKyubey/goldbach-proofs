import Mathlib

-- child 1 zh: 普通哥德巴赫例外：H ≥ X^(7/120+ε)（H ≤ X）时，[X−H, X] 中不能写成两素数之和的偶数至多 C·H/(1+log X)^A。这就是 Grimmelt 的短区间例外集定理（arXiv:1910.05187）。
-- child 1 en: Plain Goldbach exceptions: for H ≥ X^(7/120+ε) (H ≤ X) the even numbers in [X−H, X] that are not a sum of two primes number at most C·H/(1+log X)^A. This is Grimmelt's short-interval exceptional-set theorem (arXiv:1910.05187).
-- child 2 zh: 中心化的新增损失：同一范围内，是两素数之和、但在以 n/2 为中心、半径约 (n/2)^(3/4) 的窗口中没有对称素数对 p + p′ = n 的偶数，至多 C·H/(1+log X)^A。这一段承载两素数相距不超过 n^(3/4) 这一约束的全部内容。
-- child 2 en: The extra loss from centring: in the same range, the even numbers that are sums of two primes but have no prime pair p + p′ = n inside the window of radius about (n/2)^(3/4) around n/2 number at most C·H/(1+log X)^A. This part carries all content of the constraint that the two primes are within n^(3/4).

theorem Conjectures.Cuts.Cut2347ac49ec805b472a1bc779
    (h₁ : ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑{x12 ∈ Finset.Icc (x7 - x8) x7 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4)
    (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) =>   have x2 : ℕ := Min.min x1 (x1 ^ (3 : ℕ) / (2 : ℕ)).sqrt.sqrt;   have x3 : Finset ℕ := Finset.filter Nat.Prime (Finset.Icc (x1 - x2) x1);   have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Icc x1 (x1 + x2));   (((∑ x5 ∈ x3, (Polynomial.monomial x5 : ℕ → Polynomial ℕ) (1 : ℕ)) * ∑ x5 ∈ x4, (Polynomial.monomial x5 : ℕ → Polynomial ℕ) (1 : ℕ)).coeff : ℕ → ℕ) ((2 : ℕ) * x1); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑{x12 ∈ Finset.Icc (x7 - x8) x7 | Even x12 ∧ (0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ∧ x1 (x12 / (2 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) =>   have x2 : ℕ := Min.min x1 (x1 ^ (3 : ℕ) / (2 : ℕ)).sqrt.sqrt;   have x3 : Finset ℕ := Finset.filter Nat.Prime (Finset.Icc (x1 - x2) x1);   have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Icc x1 (x1 + x2));   (((∑ x5 ∈ x3, (Polynomial.monomial x5 : ℕ → Polynomial ℕ) (1 : ℕ)) * ∑ x5 ∈ x4, (Polynomial.monomial x5 : ℕ → Polynomial ℕ) (1 : ℕ)).coeff : ℕ → ℕ) ((2 : ℕ) * x1); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑{x12 ∈ Finset.Icc (x7 - x8) x7 | Even x12 ∧ x1 (x12 / (2 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  dsimp only at h₂ ⊢
  intro ε hε A
  obtain ⟨C₁, hC₁, T₁, k₁⟩ := h₁ ε hε A
  obtain ⟨C₂, hC₂, T₂, k₂⟩ := h₂ ε hε A
  refine ⟨C₁ + C₂, by positivity, max T₁ T₂, fun X H hX hHX hlo => ?_⟩
  have b₁ := k₁ X H (le_trans (le_max_left _ _) hX) hHX hlo
  have b₂ := k₂ X H (le_trans (le_max_right _ _) hX) hHX hlo
  refine le_trans ?_ (le_trans (add_le_add b₁ b₂) (le_of_eq (by ring)))
  norm_cast
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro n hn
  rw [Finset.mem_filter] at hn
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases hg : (0 : ℕ) < {x13 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (n - x13)}.card
  · exact Or.inr ⟨hn.1, hn.2.1, hg, hn.2.2⟩
  · exact Or.inl ⟨hn.1, hn.2.1, hg⟩
