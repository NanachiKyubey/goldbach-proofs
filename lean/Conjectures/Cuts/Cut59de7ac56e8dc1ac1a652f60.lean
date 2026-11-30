import Mathlib

-- Cut for L-twin-primes-cut-354576e93b5236036019b93d (module Conjectures.Cuts.Cut59de7ac56e8dc1ac1a652f60).
-- child 1 zh: 小范围 x2 ≤ 10^6：对每个截点基数 x1，所有 x1 ≤ x2 ≤ 10^6 的 x2 都满足计数下界。
--            这一段是有限命题，可由直接核算或证书模块处理。
-- child 1 en: The small range x2 <= 10^6: for every base point x1, every x2 with x1 <= x2 <= 10^6
--            satisfies the counting lower bound. This is a finite claim.
-- child 2 zh: 大范围 10^6 < x2：对每个截点基数 x1，所有 x2 > 10^6 都满足计数下界。
--            asymptotics 的全部内容都在这一支。
-- child 2 en: The large range 10^6 < x2: for every base point x1, every x2 above the threshold
--            satisfies the counting lower bound. All of the asymptotic content sits here.
-- The parent fixes x1 = 0 and splits on the threshold.

theorem Conjectures.Cuts.Cut59de7ac56e8dc1ac1a652f60
    (h₁ : ∀ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card)
    (h₂ : ∀ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000000 : ℕ) < x2 → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card := by
  refine ⟨0, ?_⟩
  intro x2 hx
  by_cases h : x2 ≤ (1000000 : ℕ)
  · exact h₁ 0 x2 hx h
  · exact h₂ 0 x2 hx (Nat.lt_of_not_le h)
