import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- child 1 en: On every admissible short window, bound the number of even n with at most twice sqrt(n) rounded down times the base-two integer logarithm of n ordered prime-power pairs, saving the thousandth power of one plus log X.
-- child 1 zh: 在每个容许短窗内，估计有序素数幂配对数至多为两倍整数平方根乘以二进整数对数的偶数个数，取得一千次对数幂的节省。
-- child 2 en: At every n, bound ordered prime-power pairs with a nonprime endpoint by twice the integer square root of n times its base-two integer logarithm.
-- child 2 zh: 对每个自然数 n，含非素数端点的有序素数幂配对至多有两倍整数平方根乘以二进整数对数个。

theorem Conjectures.Cuts.Cutd9b6e7a8b18e5a39afa28799
    (lowCount : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X H : ℕ,
      T ≤ X → H ≤ X → (X : ℝ) ^ ((1 / 18 : ℝ) + ε) ≤ (H : ℝ) →
      (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) →
      (((Finset.Icc (X - H) X).filter (fun n =>
        Even n ∧ ((Finset.range (n + 1)).filter (fun p =>
          IsPrimePow p ∧ IsPrimePow (n - p))).card ≤ 2 * n.sqrt * Nat.log 2 n)).card : ℝ)
        ≤ C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ (1000 : ℕ))
    (properPairs : (∀ (x1 : ℕ), {x2 ∈ Finset.range (x1 + (1 : ℕ)) | IsPrimePow x2 ∧ IsPrimePow (x1 - x2) ∧ ¬(Nat.Prime x2 ∧ Nat.Prime (x1 - x2))}.card ≤ (2 : ℕ) * x1.sqrt * Nat.log (2 : ℕ) x1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ x3 ≤ (1000 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x3) := by
  intro ε hε A hA
  obtain ⟨C, hC, T, estimate⟩ := lowCount ε hε
  refine ⟨C, hC, T, ?_⟩
  intro X H hX hHX hlo hhi
  let primePairs (n : ℕ) := (Finset.range (n + 1)).filter (fun p =>
    Nat.Prime p ∧ Nat.Prime (n - p))
  let powers (n : ℕ) := (Finset.range (n + 1)).filter (fun p =>
    IsPrimePow p ∧ IsPrimePow (n - p))
  let bad := (Finset.Icc (X - H) X).filter (fun n => Even n ∧ ¬ 0 < (primePairs n).card)
  let low := (Finset.Icc (X - H) X).filter (fun n =>
    Even n ∧ (powers n).card ≤ 2 * n.sqrt * Nat.log 2 n)
  have cover : bad ⊆ low := by
    apply Finset.monotone_filter_right
    intro n _ hn
    obtain ⟨he, hzero⟩ := hn
    refine ⟨he, ?_⟩
    refine le_trans (Finset.card_le_card ?_) (properPairs n)
    intro p hp
    obtain ⟨hr, hpow⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hr, hpow.1, hpow.2, ?_⟩
    intro hpr
    exact hzero (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hr, hpr⟩⟩)
  have hlog : 1 ≤ 1 + Real.log (X : ℝ) :=
    le_add_of_nonneg_right (Real.log_natCast_nonneg X)
  have hpos : 0 < 1 + Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one hlog
  calc
    (bad.card : ℝ) ≤ (low.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card cover)
    _ ≤ C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ (1000 : ℕ) := estimate X H hX hHX hlo hhi
    _ ≤ C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
      div_le_div_of_nonneg_left (mul_nonneg hC.le (Nat.cast_nonneg H))
        (pow_pos hpos A) (pow_le_pow_right₀ hlog hA)
