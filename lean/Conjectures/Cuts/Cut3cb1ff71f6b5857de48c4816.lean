import Mathlib

-- child 1 zh: 对小半区间 x10 不超过一百万的部分，加权符号差的平移倒数和被 x10 的平方根量级控制。
-- child 1 en: On the small range x10 at most one million the shifted reciprocal sum is bounded by the square-root scale of x10.
-- child 2 zh: 对大半区间 x10 超过一百万的部分，同一倒数和也被 x10 的平方根量级控制。
-- child 2 en: On the large range x10 above one million the same reciprocal sum is bounded by the square-root scale of x10.
-- 两个区间合起来覆盖全部 x10，因此父命题由这两个子命题拼装得到。

theorem Conjectures.Cuts.Cut3cb1ff71f6b5857de48c4816
    (h1 : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}; have x3 : ℕ → ℤ := fun (x3 : ℕ) => ↑(Nat.log (2 : ℕ) (x3 + (2 : ℕ))); have x4 : ℕ → ℤ := fun (x4 : ℕ) => (-1 : ℤ) ^ (x4 + (2 : ℕ)).primeFactorsList.length; have x5 : ℕ → ℤ := fun (x5 : ℕ) => ∑ x6 ∈ x2 x5, x3 x6 - ∑ x6 ∈ x2 x5, x3 x6 * x4 x6; have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.Icc x6 ((2 : ℕ) * x6) | x7 % (6 : ℕ) = (4 : ℕ)};  ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → x10 ≤ (1000000 : ℕ) → ∑ x12 ∈ x6 x10, (1 : ℝ) / ((1 : ℝ) + Max.max (0 : ℝ) ↑(x5 x12)) ≤ (1 : ℝ) * ↑x10 ^ ((1 : ℝ) - (1 : ℝ) / 2))
    (h2 : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}; have x3 : ℕ → ℤ := fun (x3 : ℕ) => ↑(Nat.log (2 : ℕ) (x3 + (2 : ℕ))); have x4 : ℕ → ℤ := fun (x4 : ℕ) => (-1 : ℤ) ^ (x4 + (2 : ℕ)).primeFactorsList.length; have x5 : ℕ → ℤ := fun (x5 : ℕ) => ∑ x6 ∈ x2 x5, x3 x6 - ∑ x6 ∈ x2 x5, x3 x6 * x4 x6; have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.Icc x6 ((2 : ℕ) * x6) | x7 % (6 : ℕ) = (4 : ℕ)};  ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → (1000000 : ℕ) < x10 → ∑ x12 ∈ x6 x10, (1 : ℝ) / ((1 : ℝ) + Max.max (0 : ℝ) ↑(x5 x12)) ≤ (1 : ℝ) * ↑x10 ^ ((1 : ℝ) - (1 : ℝ) / 2))
    : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}; have x3 : ℕ → ℤ := fun (x3 : ℕ) => ↑(Nat.log (2 : ℕ) (x3 + (2 : ℕ))); have x4 : ℕ → ℤ := fun (x4 : ℕ) => (-1 : ℤ) ^ (x4 + (2 : ℕ)).primeFactorsList.length; have x5 : ℕ → ℤ := fun (x5 : ℕ) => ∑ x6 ∈ x2 x5, x3 x6 - ∑ x6 ∈ x2 x5, x3 x6 * x4 x6; have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.Icc x6 ((2 : ℕ) * x6) | x7 % (6 : ℕ) = (4 : ℕ)};  ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∑ x12 ∈ x6 x10, (1 : ℝ) / ((1 : ℝ) + Max.max (0 : ℝ) ↑(x5 x12)) ≤ x8 * ↑x10 ^ ((1 : ℝ) - x7) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨(1 : ℝ) / 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  refine ⟨Max.max a b, ?_⟩
  intro x10 hx
  by_cases hT : x10 ≤ 1000000
  · exact ha x10 (le_trans (le_max_left _ _) hx) hT
  · exact hb x10 (le_trans (le_max_right _ _) hx) (Nat.lt_of_not_le hT)
