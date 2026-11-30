import Mathlib

/- L-goldbach-cut-f4329697d080a9cd3944119f, module Conjectures.Cuts.Cut180d9599ca2b8456704ddeea.
   child 1 zh: 解析核心：存在阈值，使每个更大偶数 N 的中央窗内补数为五重粗糙的素数中，N-p 的素因子个数（计重）为奇数者至少占 2/5。
   child 1 en: Analytic core: there is a threshold beyond which, for every larger even N, at least 2/5 of the central primes whose complement is five-rough have an odd number of prime factors of N-p counted with multiplicity.
   child 2 zh: 记账：1/10 为正且小于 1/5。
   child 2 en: Bookkeeping: 1/10 is positive and below 1/5.
   The parent exists a delta below 1/5; instantiating it with the fixed
   delta 1/10 turns child 1 into exactly the remaining statement. -/

theorem Conjectures.Cuts.Cut180d9599ca2b8456704ddeea
    (h₁ : ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → ((3 / 10 : ℝ) + (1 / 10 : ℝ)) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card)
    (h₂ : (0 : ℝ) < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < (1 / 5 : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 / 5 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → ((3 / 10 : ℝ) + x1) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card) := by
  obtain ⟨x2, hx2⟩ := h₁
  refine ⟨(1 / 10 : ℝ), h₂.1, h₂.2, x2, fun x3 hx3 hev => hx2 x3 hx3 hev⟩
