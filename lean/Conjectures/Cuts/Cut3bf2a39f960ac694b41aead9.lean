import Mathlib

-- child 1 zh: 普通的模 6 哥德巴赫例外：[X, 2X] 中 n ≡ 4 (mod 6)（排除同一特殊素数形式），不能写成两个模 6 余 5 的素数之和的 n 至多 C·X^(1−δ)。这是不带陈氏条件和共享条件的二元哥德巴赫例外集。
-- child 1 en: Plain Goldbach exceptions mod 6: the n ≡ 4 (mod 6) in [X, 2X] (excluding the same special prime form) that are not a sum of two primes ≡ 5 (mod 6) number at most C·X^(1−δ). This is the binary Goldbach exceptional set without the Chen and sharing conditions.
-- child 2 zh: 陈氏与共享条件的新增损失：同一范围内，有这样的普通表示、但没有 p + q 使 p、q、q+6 都是陈氏素数的 n 至多 C·X^(1−δ)。这一段承载陈氏条件以及 n 与 n+6 共享素数这一约束的全部内容。
-- child 2 en: The extra loss from the Chen and sharing conditions: in the same range, the n with such a plain representation but no p + q where p, q and q+6 are all Chen primes number at most C·X^(1−δ). This part carries all content of the Chen condition and of n and n+6 sharing a prime.

theorem Conjectures.Cuts.Cut3bf2a39f960ac694b41aead9
    (h₁ : let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, (↑{x9 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x9 % (6 : ℕ) = (4 : ℕ) ∧ {x10 ∈ Finset.range (x9 / (6 : ℕ)) | Nat.Prime ((6 : ℕ) * x10 + (5 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (x9 / (6 : ℕ) - (1 : ℕ) - x10) + (5 : ℕ))} = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4))
    (h₂ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, (↑{x9 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x9 % (6 : ℕ) = (4 : ℕ) ∧ ¬{x10 ∈ Finset.range (x9 / (6 : ℕ)) | Nat.Prime ((6 : ℕ) * x10 + (5 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (x9 / (6 : ℕ) - (1 : ℕ) - x10) + (5 : ℕ))} = ∅ ∧ x2 (x9 / (6 : ℕ)) = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4)) :
    (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, (↑{x9 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x9 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x9 / (6 : ℕ)) = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4)) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨δ₁, C₁, hδ₁, hδ₁', hC₁, N₁, k₁⟩ := h₁
  obtain ⟨δ₂, C₂, hδ₂, hδ₂', hC₂, N₂, k₂⟩ := h₂
  have hm0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hm1 : min δ₁ δ₂ < 1 := lt_of_le_of_lt (min_le_left _ _) hδ₁'
  refine ⟨min δ₁ δ₂, C₁ + C₂, hm0, hm1, by positivity, max (max N₁ N₂) 1, fun X hX => ?_⟩
  have hXN : max N₁ N₂ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hX
  have b₁ := k₁ X (le_trans (le_max_left _ _) hXN)
  have b₂ := k₂ X (le_trans (le_max_right _ _) hXN)
  refine le_trans ?_ (le_trans (add_le_add b₁ b₂) ?_)
  · norm_cast
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hg : {x10 ∈ Finset.range (n / (6 : ℕ)) | Nat.Prime ((6 : ℕ) * x10 + (5 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (n / (6 : ℕ) - (1 : ℕ) - x10) + (5 : ℕ))} = ∅
    · exact Or.inl ⟨hn.1, hn.2.1, hg, hn.2.2.2⟩
    · exact Or.inr ⟨hn.1, hn.2.1, hg, hn.2.2.1, hn.2.2.2⟩
  · have e1 : (X : ℝ) ^ (1 - δ₁) ≤ (X : ℝ) ^ (1 - min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
    have e2 : (X : ℝ) ^ (1 - δ₂) ≤ (X : ℝ) ^ (1 - min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
    calc C₁ * (X : ℝ) ^ (1 - δ₁) + C₂ * (X : ℝ) ^ (1 - δ₂)
        ≤ C₁ * (X : ℝ) ^ (1 - min δ₁ δ₂) + C₂ * (X : ℝ) ^ (1 - min δ₁ δ₂) := by
          exact add_le_add (mul_le_mul_of_nonneg_left e1 hC₁.le) (mul_le_mul_of_nonneg_left e2 hC₂.le)
      _ = (C₁ + C₂) * (X : ℝ) ^ (1 - min δ₁ δ₂) := by ring
