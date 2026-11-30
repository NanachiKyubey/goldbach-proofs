import Mathlib

-- child 1 zh: 对任意自然数 x5、x6 及任意有限自然数集 x7，对 h 从 1 到 x6 - x5 求和 x7 中满足 p + h 仍属于 x7 的 p 的个数，结果不超过 x7 元素个数的平方（纯组合双计数）。
-- child 1 en: For all naturals x5, x6 and every finite set x7 of naturals, the sum over h from 1 to x6 - x5 of the number of p in x7 with p + h in x7 is at most the square of the size of x7 (pure double counting).
-- child 2 zh: 稀疏情形：存在 c1 大于 0，使得对一切 x2 至少为 2，若 x8 不超过 x4，则非对角和 x9 h 乘以 (x9 h - 1) 对 h 求和不超过 c1 乘以 x8。
-- child 2 en: Sparse case: there is c1 greater than 0 such that for every x2 at least 2, if x8 is at most x4 then the off-diagonal sum over h of x9 h times (x9 h - 1) is at most c1 times x8.
-- child 3 zh: 稠密情形：存在 c2 大于 0，使得对一切 x2 至少为 2，若 x4 不超过 x8，则 x4 乘以非对角和 x9 h 乘以 (x9 h - 1) 对 h 求和不超过 c2 乘以 x8 的平方。
-- child 3 en: Dense case: there is c2 greater than 0 such that for every x2 at least 2, if x4 is at most x8 then x4 times the off-diagonal sum over h of x9 h times (x9 h - 1) is at most c2 times x8 squared.

theorem Conjectures.Cuts.Cut8f1f3891c6ec5a00f9cabb6e
    (h₁ : ∀ (x5 x6 : ℕ), ∀ (x7 : Finset ℕ), ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), (↑{x11 ∈ x7 | x11 + x10 ∈ x7}.card : ℝ) ≤ (↑x7.card : ℝ) ^ (2 : ℕ))
    (h₂ : ∃ (c1 : ℝ), (0 : ℝ) < c1 ∧ ∀ (x2 : ℝ), (2 : ℝ) ≤ x2 → have x4 : ℝ := Real.log x2 ^ (2 : ℕ); have x5 : ℕ := ⌊x2 / (2 : ℝ)⌋₊; have x6 : ℕ := ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊; have x7 : Finset ℕ := {x7 ∈ Finset.Ioc x5 x6 | Nat.Prime x7 ∧ Odd x7}; have x8 : ℝ := ↑x7.card ^ (2 : ℕ); have x9 : ℕ → ℝ := fun (x9 : ℕ) => ↑{x10 ∈ x7 | x10 + x9 ∈ x7}.card; x8 ≤ x4 → ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 * (x9 x10 - (1 : ℝ)) ≤ c1 * x8)
    (h₃ : ∃ (c2 : ℝ), (0 : ℝ) < c2 ∧ ∀ (x2 : ℝ), (2 : ℝ) ≤ x2 → have x4 : ℝ := Real.log x2 ^ (2 : ℕ); have x5 : ℕ := ⌊x2 / (2 : ℝ)⌋₊; have x6 : ℕ := ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊; have x7 : Finset ℕ := {x7 ∈ Finset.Ioc x5 x6 | Nat.Prime x7 ∧ Odd x7}; have x8 : ℝ := ↑x7.card ^ (2 : ℕ); have x9 : ℕ → ℝ := fun (x9 : ℕ) => ↑{x10 ∈ x7 | x10 + x9 ∈ x7}.card; x4 ≤ x8 → x4 * ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 * (x9 x10 - (1 : ℝ)) ≤ c2 * x8 ^ (2 : ℕ)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : ℕ := ⌊x2 / (2 : ℝ)⌋₊;         have x6 : ℕ := ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊;         have x7 : Finset ℕ := {x7 ∈ Finset.Ioc x5 x6 | Nat.Prime x7 ∧ Odd x7};         have x8 : ℝ := ↑x7.card ^ (2 : ℕ);         have x9 : ℕ → ℝ := fun (x9 : ℕ) => ↑{x10 ∈ x7 | x10 + x9 ∈ x7}.card;         x4 * ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 ^ (2 : ℕ) ≤ x1 * (x8 * x4 + x8 ^ (2 : ℕ))) := by
  rcases h₂ with ⟨c1, hc1, hs⟩
  rcases h₃ with ⟨c2, hc2, hd⟩
  refine ⟨(1 : ℝ) + c1 + c2, by linarith, ?_⟩
  intro x2 hx2
  have hS := hs x2 hx2
  have hD := hd x2 hx2
  intro x4 x5 x6 x7 x8 x9
  have hS' : x8 ≤ x4 → ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 * (x9 x10 - (1 : ℝ)) ≤ c1 * x8 := hS
  have hD' : x4 ≤ x8 → x4 * ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 * (x9 x10 - (1 : ℝ)) ≤ c2 * x8 ^ (2 : ℕ) := hD
  have hdiag : ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 ≤ x8 := h₁ x5 x6 x7
  have hx4 : (0 : ℝ) ≤ x4 := sq_nonneg (Real.log x2)
  have hx8 : (0 : ℝ) ≤ x8 := sq_nonneg _
  have hsplit : ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 ^ (2 : ℕ)
      = ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10
        + ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 * (x9 x10 - (1 : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  clear_value x9 x8 x7 x6 x5 x4
  clear hS hD hs hd h₁
  rw [hsplit, mul_add]
  have hdiag' : x4 * ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 ≤ x4 * x8 :=
    mul_le_mul_of_nonneg_left hdiag hx4
  have hp1 : (0 : ℝ) ≤ c1 * (x8 * x8) := mul_nonneg hc1.le (mul_nonneg hx8 hx8)
  have hp2 : (0 : ℝ) ≤ c2 * (x8 * x4) := mul_nonneg hc2.le (mul_nonneg hx8 hx4)
  have hp3 : (0 : ℝ) ≤ c2 * (x8 * x8) := mul_nonneg hc2.le (mul_nonneg hx8 hx8)
  have hp4 : (0 : ℝ) ≤ x8 * x8 := mul_nonneg hx8 hx8
  have hp5 : (0 : ℝ) ≤ c1 * (x8 * x4) := mul_nonneg hc1.le (mul_nonneg hx8 hx4)
  rcases le_total x8 x4 with hle | hle
  · have hoff : x4 * ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 * (x9 x10 - (1 : ℝ))
        ≤ x4 * (c1 * x8) := mul_le_mul_of_nonneg_left (hS' hle) hx4
    nlinarith [hdiag', hoff, hp1, hp2, hp3, hp4]
  · have hoff := hD' hle
    nlinarith [hdiag', hoff, hp1, hp2, hp3, hp4, hp5]
