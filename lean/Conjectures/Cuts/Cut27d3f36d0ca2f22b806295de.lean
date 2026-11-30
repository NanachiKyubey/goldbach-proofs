import Mathlib

-- child 1 zh: 二次序列上的普通哥德巴赫例外：对平方指标 m = k² ≤ X²（排除同一特殊素数形式），6m+4 不能写成两个模 6 余 5 的素数之和的 m 至多 X^(1−δ)。这是多项式值上哥德巴赫例外集（Perelli 型）的问题。
-- child 1 en: Plain Goldbach exceptions on the quadratic sequence: for square indices m = k² ≤ X² (excluding the same special prime form), the m for which 6m+4 is not a sum of two primes ≡ 5 (mod 6) number at most X^(1−δ). This is a Goldbach exceptional-set problem on polynomial values (Perelli type).
-- child 2 zh: 陈氏约束的新增损失：同一批平方指标中，6m+4 是两个模 6 余 5 的素数之和、但不是两个这样的陈氏素数之和的 m 至多 X^(1−δ)。这一段承载 p+2 至多两个素因子这一约束的全部内容。
-- child 2 en: The extra loss from the Chen condition: among the same square indices, the m for which 6m+4 is a sum of two primes ≡ 5 (mod 6) but not of two such Chen primes number at most X^(1−δ). This part carries all content of the condition that p+2 has at most two prime factors.

theorem Conjectures.Cuts.Cut27d3f36d0ca2f22b806295de
    (h₁ : let x2 : ℕ → Prop := fun (x2 : ℕ) => ¬((x2 = (1 : ℕ) ∨ (3 : ℕ) ∣ x2) ∧ Nat.Prime ((6 : ℕ) * x2 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 + (1 : ℕ))) ∧ ¬{x3 ∈ Finset.range x2 | Nat.Prime ((6 : ℕ) * x3 + (5 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ))}.Nonempty; ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc (1 : ℕ) (x5 ^ (2 : ℕ)) | x7.sqrt ^ (2 : ℕ) = x7 ∧ x2 x7}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3))
    (h₂ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => ¬((x2 = (1 : ℕ) ∨ (3 : ℕ) ∣ x2) ∧ Nat.Prime ((6 : ℕ) * x2 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 + (1 : ℕ))) ∧ {x3 ∈ Finset.range x2 | Nat.Prime ((6 : ℕ) * x3 + (5 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ))}.Nonempty ∧ ¬{x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ))}.Nonempty; ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc (1 : ℕ) (x5 ^ (2 : ℕ)) | x7.sqrt ^ (2 : ℕ) = x7 ∧ x2 x7}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) :
    (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => ¬((x2 = (1 : ℕ) ∨ (3 : ℕ) ∣ x2) ∧ Nat.Prime ((6 : ℕ) * x2 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 + (1 : ℕ))) ∧ ¬{x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ))}.Nonempty; ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc (1 : ℕ) (x5 ^ (2 : ℕ)) | x7.sqrt ^ (2 : ℕ) = x7 ∧ x2 x7}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨δ₁, hδ₁, hδ₁', N₁, k₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂', N₂, k₂⟩ := h₂
  have hm0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hm1 : min δ₁ δ₂ < 1 := lt_of_le_of_lt (min_le_left _ _) hδ₁'
  refine ⟨min δ₁ δ₂ / 2, by positivity, by linarith, max (max N₁ N₂) (max 1 ⌈(4 : ℝ) ^ (1 / min δ₁ δ₂)⌉₊),
    fun X hX => ?_⟩
  have hXN : max N₁ N₂ ≤ X := le_trans (le_max_left _ _) hX
  have hXc : max 1 ⌈(4 : ℝ) ^ (1 / min δ₁ δ₂)⌉₊ ≤ X := le_trans (le_max_right _ _) hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hXc
  have hX4 : (4 : ℝ) ^ (1 / min δ₁ δ₂) ≤ (X : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hXc)
  have b₁ := k₁ X (le_trans (le_max_left _ _) hXN)
  have b₂ := k₂ X (le_trans (le_max_right _ _) hXN)
  refine le_trans ?_ (le_trans (add_le_add b₁ b₂) ?_)
  · norm_cast
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hg : {x3 ∈ Finset.range n | Nat.Prime ((6 : ℕ) * x3 + (5 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (n - (1 : ℕ) - x3) + (5 : ℕ))}.Nonempty
    · exact Or.inr ⟨hn.1, hn.2.1, hn.2.2.1, hg, hn.2.2.2⟩
    · exact Or.inl ⟨hn.1, hn.2.1, hn.2.2.1, hg⟩
  · have hX0 : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le one_pos hX1
    have e1 : (X : ℝ) ^ (1 - δ₁) ≤ (X : ℝ) ^ (1 - min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
    have e2 : (X : ℝ) ^ (1 - δ₂) ≤ (X : ℝ) ^ (1 - min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (min δ₁ δ₂ / 2) := by
      have hq : ((4 : ℝ) ^ (1 / min δ₁ δ₂)) ^ (min δ₁ δ₂ / 2) = 2 := by
        rw [← Real.rpow_mul (by norm_num)]
        have : 1 / min δ₁ δ₂ * (min δ₁ δ₂ / 2) = (1 / 2 : ℝ) := by field_simp
        rw [this, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (2 : ℝ) = ((4 : ℝ) ^ (1 / min δ₁ δ₂)) ^ (min δ₁ δ₂ / 2) := hq.symm
        _ ≤ (X : ℝ) ^ (min δ₁ δ₂ / 2) := Real.rpow_le_rpow (by positivity) hX4 (by positivity)
    have hsplit : (X : ℝ) ^ (1 - min δ₁ δ₂ / 2)
        = (X : ℝ) ^ (min δ₁ δ₂ / 2) * (X : ℝ) ^ (1 - min δ₁ δ₂) := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring
    have hpos : 0 ≤ (X : ℝ) ^ (1 - min δ₁ δ₂) := Real.rpow_nonneg hX0.le _
    rw [hsplit]
    calc (X : ℝ) ^ (1 - δ₁) + (X : ℝ) ^ (1 - δ₂) ≤ 2 * (X : ℝ) ^ (1 - min δ₁ δ₂) := by linarith
      _ ≤ (X : ℝ) ^ (min δ₁ δ₂ / 2) * (X : ℝ) ^ (1 - min δ₁ δ₂) := mul_le_mul_of_nonneg_right h2 hpos
