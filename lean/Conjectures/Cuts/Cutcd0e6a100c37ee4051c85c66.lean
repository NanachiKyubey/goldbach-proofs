import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- Cut of L-twin-primes-cut-a96389a36c2089912ecb0d4a (module Conjectures.Cuts.Cutcd0e6a100c37ee4051c85c66).
--
-- child 1 zh: 奇偶性化简。在二倍区间内且 x2 至少为 3 时，孪生素数对的左端点必定为奇数
--             （若左端点为 2 则右端点 4 不是素数），因此加了奇性条件的过滤集与原过滤集完全相等。
--             这一支只用素数等于 2 或为奇数这一事实，不需要任何分布性输入，可独立闭合。
-- child 1 en: Parity reduction. Inside the dyadic window with x2 at least 3, the left end of a
--             twin prime pair must be odd (a left end 2 would force the right end 4, not prime),
--             so the odd-filtered set equals the original filtered set. This branch only uses that
--             a prime is either 2 or odd, hence needs no distributional input and closes on its own.
--
-- child 2 zh: 核心计数下界。存在阈值 N，使得所有 x2 至少为 N 且至少为 3 时，奇性过滤后的
--             孪生素数对数目仍至少为 x2 除以对数平方。全部渐近内容都留在这里。
-- child 2 en: Core counting bound. There is a threshold N such that for every x2 at least N and at
--             least 3, the odd-filtered twin-pair count is still at least x2 over squared log.
--             All of the asymptotic content sits in this branch.

theorem Conjectures.Cuts.Cutcd0e6a100c37ee4051c85c66
    (h₁ : ∀ (x2 : ℕ), 3 ≤ x2 →
      {x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))} =
      {x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Odd x4 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))})
    (h₂ : ∃ (N : ℕ), ∀ (x2 : ℕ), N ≤ x2 → 3 ≤ x2 →
      ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤
        ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Odd x4 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) :
    ∃ (x1 : ℕ), (∀ (x2 : ℕ), (0 : ℤ) ≤ ↑x2) ∧ ∀ (x2 : ℕ), x1 ≤ x2 → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card := by
  obtain ⟨N, hN⟩ := h₂
  refine ⟨max N 3, ?_, ?_⟩
  · intro x2
    exact Int.natCast_nonneg x2
  · intro x2 hx
    have hNx : N ≤ x2 := le_trans (le_max_left N 3) hx
    have h3x : 3 ≤ x2 := le_trans (le_max_right N 3) hx
    rw [h₁ x2 h3x]
    exact hN x2 hNx h3x
