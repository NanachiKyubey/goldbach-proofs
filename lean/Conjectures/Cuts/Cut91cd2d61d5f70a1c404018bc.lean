import Mathlib

-- child 1 zh: 普通哥德巴赫例外：在同一批平方根尺度区块 [kH, (k+1)H)（H ≤ k ≤ 8H）中，n ≡ 4 (mod 6) 且不能写成两素数之和的数至多 H^(1−δ)。
-- child 1 en: Plain Goldbach exceptions: in the same square-root-scale blocks [kH, (k+1)H) with H ≤ k ≤ 8H, the numbers n ≡ 4 (mod 6) that are not a sum of two primes number at most H^(1−δ).
-- child 2 zh: 陈氏约束的新增损失：同一批区块中，n ≡ 4 (mod 6)、是两素数之和、但没有两个陈氏素数之和表示的数至多 H^(1−δ)。这一段承载 p+2 与 q+2 至多两个素因子这一约束的全部内容。
-- child 2 en: The extra loss from the Chen condition: in the same blocks, the numbers n ≡ 4 (mod 6) that are sums of two primes but not of two Chen primes number at most H^(1−δ). This part carries all content of the condition that p+2 and q+2 have at most two prime factors.

theorem Conjectures.Cuts.Cut91cd2d61d5f70a1c404018bc
    (h₁ : let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x3 ∧ Nat.Prime (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), x5 ≤ x7 → x7 ≤ (8 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3))
    (h₂ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ ¬{x3 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x3 ∧ Nat.Prime (x2 - x3)}.card = (0 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), x5 ≤ x7 → x7 ≤ (8 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) :
    (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), x5 ≤ x7 → x7 ≤ (8 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨δ₁, hδ₁, hδ₁', N₁, k₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂', N₂, k₂⟩ := h₂
  have hm0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hm1 : min δ₁ δ₂ < 1 := lt_of_le_of_lt (min_le_left _ _) hδ₁'
  refine ⟨min δ₁ δ₂ / 2, by positivity, by linarith, max (max N₁ N₂) (max 1 ⌈(4 : ℝ) ^ (1 / min δ₁ δ₂)⌉₊),
    fun H hH k hk1 hk2 => ?_⟩
  have hHN : max N₁ N₂ ≤ H := le_trans (le_max_left _ _) hH
  have hHc : max 1 ⌈(4 : ℝ) ^ (1 / min δ₁ δ₂)⌉₊ ≤ H := le_trans (le_max_right _ _) hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hHc
  have hH4 : (4 : ℝ) ^ (1 / min δ₁ δ₂) ≤ (H : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hHc)
  have b₁ := k₁ H (le_trans (le_max_left _ _) hHN) k hk1 hk2
  have b₂ := k₂ H (le_trans (le_max_right _ _) hHN) k hk1 hk2
  refine le_trans ?_ (le_trans (add_le_add b₁ b₂) ?_)
  · norm_cast
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hg : {x3 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x3 ∧ Nat.Prime (n - x3)}.card = (0 : ℕ)
    · exact Or.inl ⟨hn.1, hn.2.1, hg⟩
    · exact Or.inr ⟨hn.1, hn.2.1, hg, hn.2.2⟩
  · have hH0 : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le one_pos hH1
    have e1 : (H : ℝ) ^ (1 - δ₁) ≤ (H : ℝ) ^ (1 - min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_left δ₁ δ₂])
    have e2 : (H : ℝ) ^ (1 - δ₂) ≤ (H : ℝ) ^ (1 - min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_right δ₁ δ₂])
    have h2 : (2 : ℝ) ≤ (H : ℝ) ^ (min δ₁ δ₂ / 2) := by
      have hq : ((4 : ℝ) ^ (1 / min δ₁ δ₂)) ^ (min δ₁ δ₂ / 2) = 2 := by
        rw [← Real.rpow_mul (by norm_num)]
        have : 1 / min δ₁ δ₂ * (min δ₁ δ₂ / 2) = (1 / 2 : ℝ) := by field_simp
        rw [this, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (2 : ℝ) = ((4 : ℝ) ^ (1 / min δ₁ δ₂)) ^ (min δ₁ δ₂ / 2) := hq.symm
        _ ≤ (H : ℝ) ^ (min δ₁ δ₂ / 2) := Real.rpow_le_rpow (by positivity) hH4 (by positivity)
    have hsplit : (H : ℝ) ^ (1 - min δ₁ δ₂ / 2)
        = (H : ℝ) ^ (min δ₁ δ₂ / 2) * (H : ℝ) ^ (1 - min δ₁ δ₂) := by
      rw [← Real.rpow_add hH0]
      congr 1
      ring
    have hpos : 0 ≤ (H : ℝ) ^ (1 - min δ₁ δ₂) := Real.rpow_nonneg hH0.le _
    rw [hsplit]
    calc (H : ℝ) ^ (1 - δ₁) + (H : ℝ) ^ (1 - δ₂) ≤ 2 * (H : ℝ) ^ (1 - min δ₁ δ₂) := by linarith
      _ ≤ (H : ℝ) ^ (min δ₁ δ₂ / 2) * (H : ℝ) ^ (1 - min δ₁ δ₂) := mul_le_mul_of_nonneg_right h2 hpos
