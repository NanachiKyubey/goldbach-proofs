import Mathlib

-- child 1 zh: 存在常数 x1 大于 0，使得对一切实数 x2 至少为 2，记 x4 为 log x2 的平方，x7 为区间 (x2/2, (x2 + 123 x4)/2] 中的奇素数集合，x8 为其元素个数的平方，x9 h 为 x7 中满足 p + h 仍属于 x7 的 p 的个数，则 x4 乘以 x9 h 的平方对 h 从 1 到区间长度求和，不超过 x1 乘以 (x8 x4 + x8 的平方)。
-- child 1 en: There is a constant x1 greater than 0 such that for every real x2 at least 2, writing x4 for the square of log x2, x7 for the set of odd primes in (x2/2, (x2 + 123 x4)/2], x8 for the square of its size, and x9 h for the number of p in x7 with p + h also in x7, the quantity x4 times the sum over h from 1 to the interval length of the square of x9 h is at most x1 times (x8 x4 + x8 squared).
-- child 2 zh: 对任意实数 x4、自然数 m 与函数 f，(x4 f k) 的平方对 k 从 1 到 m 求和，不超过 x4 乘以 (x4 乘以 f k 的平方对 k 从 1 到 m 的和)。
-- child 2 en: For every real x4, natural number m and function f, the sum over k from 1 to m of the square of (x4 times f k) is at most x4 times (x4 times the sum over k from 1 to m of the square of f k).

theorem Conjectures.Cuts.Cut425e97becb5890901d2cf711
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℝ), (2 : ℝ) ≤ x2 → have x4 : ℝ := Real.log x2 ^ (2 : ℕ); have x5 : ℕ := ⌊x2 / (2 : ℝ)⌋₊; have x6 : ℕ := ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊; have x7 : Finset ℕ := {x7 ∈ Finset.Ioc x5 x6 | Nat.Prime x7 ∧ Odd x7}; have x8 : ℝ := ↑x7.card ^ (2 : ℕ); have x9 : ℕ → ℝ := fun (x9 : ℕ) => ↑{x10 ∈ x7 | x10 + x9 ∈ x7}.card; x4 * ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x10 ^ (2 : ℕ) ≤ x1 * (x8 * x4 + x8 ^ (2 : ℕ)))
    (h₂ : ∀ (x4 : ℝ) (m : ℕ) (f : ℕ → ℝ), ∑ k ∈ Finset.Icc (1 : ℕ) m, (x4 * f k) ^ (2 : ℕ) ≤ x4 * (x4 * ∑ k ∈ Finset.Icc (1 : ℕ) m, f k ^ (2 : ℕ))) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : ℕ := ⌊x2 / (2 : ℝ)⌋₊;         have x6 : ℕ := ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊;         have x7 : Finset ℕ := {x7 ∈ Finset.Ioc x5 x6 | Nat.Prime x7 ∧ Odd x7};         have x8 : ℝ := ↑x7.card ^ (2 : ℕ);         have x9 : ℕ → ℝ := fun (x9 : ℕ) => ↑{x10 ∈ x7 | x10 + x9 ∈ x7}.card;         ∑ x10 ∈ Finset.Icc (1 : ℕ) (x6 - x5), (x4 * x9 x10) ^ (2 : ℕ) ≤ x1 * x4 * (x8 * x4 + x8 ^ (2 : ℕ))) := by
  rcases h₁ with ⟨c, hc_pos, hc⟩
  refine ⟨c, hc_pos, ?_⟩
  intro x2 hx2
  have h1_bound := hc x2 hx2
  dsimp only at h1_bound ⊢
  have hx4_nn : (0 : ℝ) ≤ Real.log x2 ^ (2 : ℕ) := sq_nonneg (Real.log x2)
  refine le_trans (h₂ _ _ _) ?_
  have h3 := mul_le_mul_of_nonneg_left h1_bound hx4_nn
  exact le_of_le_of_eq h3 (by ring)
