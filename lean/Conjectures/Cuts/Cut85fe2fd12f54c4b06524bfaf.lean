import Mathlib

-- child 1 zh: 普通哥德巴赫例外集的幂节省：[4, X] 中不能写成两素数之和的偶数至多 X^(1−δ)。这是 Montgomery–Vaughan（1975）的例外集定理。
-- child 1 en: Power saving for the plain Goldbach exceptional set: the even numbers in [4, X] that are not a sum of two primes number at most X^(1−δ). This is the Montgomery–Vaughan (1975) exceptional-set theorem.
-- child 2 zh: 移位陈氏约束的新增损失：对 |h|, |k| ≤ (log X)^K 的非零偶数移位，满足模 3 可容许条件、是两素数之和、但没有 p + q 使 p+h 与 q+k 至多两个素因子的偶数至多 X^(1−δ)。这一段承载移位陈氏条件的全部内容。
-- child 2 en: The extra loss from the shifted Chen condition: for nonzero even shifts with |h|, |k| ≤ (log X)^K, the admissible even numbers that are sums of two primes but have no p + q with p+h and q+k having at most two prime factors number at most X^(1−δ). This part carries all content of the shifted Chen condition.

theorem Conjectures.Cuts.Cut85fe2fd12f54c4b06524bfaf
    (h₁ : ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (↑{x16 ∈ Finset.Icc (4 : ℕ) x6 | Even x16 ∧ {x17 ∈ Finset.range (x16 + (1 : ℕ)) | Nat.Prime x17 ∧ Nat.Prime (x16 - x17)}.card = (0 : ℕ)}.card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4))
    (h₂ : let x1 : ℕ → ℤ → ℤ → Prop := fun (x1 : ℕ) (x2 x3 : ℤ) => (3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∨ (3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x3 ∨ ¬(3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x2 ∨ ¬(3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ (3 : ℤ) ∣ (↑x1 : ℤ) - x2 - x3; have x2 : ℕ → ℤ → ℤ → Finset ℕ := fun (x2 : ℕ) (x3 x4 : ℤ) => {x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x2 - x5) ∧ (1 : ℤ) < (↑x5 : ℤ) + x3 ∧ (1 : ℤ) < (↑(x2 - x5) : ℤ) + x4 ∧ ((↑x5 : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x2 - x5) : ℤ) + x4).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x3 : ℕ),   ∃ (x4 : ℝ),     (0 : ℝ) < x4 ∧       x4 < (1 : ℝ) ∧         ∃ (x5 : ℕ),           ∀ (x6 : ℕ),             x5 ≤ x6 →               ∀ (x8 x9 : ℤ),                 x8 ≠ (0 : ℤ) →                   x9 ≠ (0 : ℤ) →                     Even x8 →                       Even x9 →                         (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                           (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                             let x16 : ℕ → Prop := fun (x16 : ℕ) => Even x16 ∧ x1 x16 x8 x9 ∧ ¬{x17 ∈ Finset.range (x16 + (1 : ℕ)) | Nat.Prime x17 ∧ Nat.Prime (x16 - x17)}.card = (0 : ℕ) ∧ (x2 x16 x8 x9).card = (0 : ℕ);                             (↑(Finset.filter x16 (Finset.Icc (4 : ℕ) x6)).card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4)) :
    (let x1 : ℕ → ℤ → ℤ → Prop := fun (x1 : ℕ) (x2 x3 : ℤ) => (3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∨ (3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x3 ∨ ¬(3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x2 ∨ ¬(3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ (3 : ℤ) ∣ (↑x1 : ℤ) - x2 - x3; have x2 : ℕ → ℤ → ℤ → Finset ℕ := fun (x2 : ℕ) (x3 x4 : ℤ) => {x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x2 - x5) ∧ (1 : ℤ) < (↑x5 : ℤ) + x3 ∧ (1 : ℤ) < (↑(x2 - x5) : ℤ) + x4 ∧ ((↑x5 : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x2 - x5) : ℤ) + x4).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x3 : ℕ),   ∃ (x4 : ℝ),     (0 : ℝ) < x4 ∧       x4 < (1 : ℝ) ∧         ∃ (x5 : ℕ),           ∀ (x6 : ℕ),             x5 ≤ x6 →               ∀ (x8 x9 : ℤ),                 x8 ≠ (0 : ℤ) →                   x9 ≠ (0 : ℤ) →                     Even x8 →                       Even x9 →                         (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                           (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                             let x16 : ℕ → Prop := fun (x16 : ℕ) => Even x16 ∧ x1 x16 x8 x9 ∧ (x2 x16 x8 x9).card = (0 : ℕ);                             (↑(Finset.filter x16 (Finset.Icc (4 : ℕ) x6)).card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4)) := by
  dsimp only at h₂ ⊢
  intro K
  obtain ⟨δ₁, hδ₁, hδ₁', N₁, k₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂', N₂, k₂⟩ := h₂ K
  have hm0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hm1 : min δ₁ δ₂ < 1 := lt_of_le_of_lt (min_le_left _ _) hδ₁'
  refine ⟨min δ₁ δ₂ / 2, by positivity, by linarith, max (max N₁ N₂) (max 1 ⌈(4 : ℝ) ^ (1 / min δ₁ δ₂)⌉₊),
    fun X hX a b ha hb hea heb hla hlb => ?_⟩
  have hXN : max N₁ N₂ ≤ X := le_trans (le_max_left _ _) hX
  have hXc : max 1 ⌈(4 : ℝ) ^ (1 / min δ₁ δ₂)⌉₊ ≤ X := le_trans (le_max_right _ _) hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hXc
  have hX4 : (4 : ℝ) ^ (1 / min δ₁ δ₂) ≤ (X : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hXc)
  have b₁ := k₁ X (le_trans (le_max_left _ _) hXN)
  have b₂ := k₂ X (le_trans (le_max_right _ _) hXN) a b ha hb hea heb hla hlb
  refine le_trans ?_ (le_trans (add_le_add b₁ b₂) ?_)
  · norm_cast
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hg : {x17 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x17 ∧ Nat.Prime (n - x17)}.card = (0 : ℕ)
    · exact Or.inl ⟨hn.1, hn.2.1, hg⟩
    · exact Or.inr ⟨hn.1, hn.2.1, hn.2.2.1, hg, hn.2.2.2⟩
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
