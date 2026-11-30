import Mathlib

-- child 1 zh: 小模数子族（3 ≤ q ≤ 12）在同一网格节点上的下界：此范围内每个 Dirichlet L 函数的导子不超过 12，
-- 显式零点证书的规模最小，可最先闭合以缩小剩余战场的数值验证负担。
-- child 1 en: The same grid-node lower bound restricted to the small-modulus family 3 ≤ q ≤ 12,
-- where every Dirichlet L-function has conductor at most 12, so the explicit zero certificates are smallest.
-- child 2 zh: 补族（12 < q ≤ 105）在同一网格节点上的下界。
-- child 2 en: The same grid-node lower bound restricted to the complementary family 12 < q ≤ 105.

theorem Conjectures.Cuts.Cut77cf3bfbc83315c074876945
    (h₁ : ∀ (q a j : ℕ), (3 : ℕ) ≤ q → q ≤ (12 : ℕ) → a < q → a.Coprime q →
      ↑(Min.min ((10 : ℕ) ^ (10 : ℕ)) ((8000000000 : ℕ) + (175000 : ℕ) * q.totient * j)) /
        ↑q.totient -
        ∑ k ∈ Finset.range (Min.min ((10 : ℕ) ^ (10 : ℕ))
            ((8000000000 : ℕ) + (175000 : ℕ) * q.totient * j) + (1 : ℕ)) with k % q = a % q,
        ArithmeticFunction.vonMangoldt k ≤ (180000 : ℝ))
    (h₂ : ∀ (q a j : ℕ), (3 : ℕ) ≤ q → (12 : ℕ) < q → q ≤ (105 : ℕ) → a < q → a.Coprime q →
      ↑(Min.min ((10 : ℕ) ^ (10 : ℕ)) ((8000000000 : ℕ) + (175000 : ℕ) * q.totient * j)) /
        ↑q.totient -
        ∑ k ∈ Finset.range (Min.min ((10 : ℕ) ^ (10 : ℕ))
            ((8000000000 : ℕ) + (175000 : ℕ) * q.totient * j) + (1 : ℕ)) with k % q = a % q,
        ArithmeticFunction.vonMangoldt k ≤ (180000 : ℝ)) :
    (∀ (x1 x2 x3 : ℕ),   (3 : ℕ) ≤ x1 →     x1 ≤ (105 : ℕ) →       x2 < x1 →         x2.Coprime x1 →           have x8 : ℕ := Min.min ((10 : ℕ) ^ (10 : ℕ)) ((8000000000 : ℕ) + (175000 : ℕ) * x1.totient * x3);           ↑x8 / ↑x1.totient - ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 ≤ (180000 : ℝ)) := by
  intro x1 x2 x3 hlo hhi ha hcop
  by_cases hr : x1 ≤ 12
  · exact h₁ x1 x2 x3 hlo hr ha hcop
  · exact h₂ x1 x2 x3 hlo (by omega) hhi ha hcop
