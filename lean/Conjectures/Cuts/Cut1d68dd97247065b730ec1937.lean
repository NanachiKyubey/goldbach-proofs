import Mathlib

/- L-goldbach-cut-2157a709fa0b3dc3b1657a59, module Conjectures.Cuts.Cut1d68dd97247065b730ec1937.
   child 1 zh: 模数 6 和 7 的等差素数分布，误差不超过 x3 除以 840 与 log x3 之积。
   child 1 en: For moduli six and seven the prime distribution error is at most x3 divided by 840 times log x3.
   child 2 zh: 模数 8 至 10 的等差素数分布，误差不超过 x3 除以 840 与 log x3 之积。
   child 2 en: For moduli eight through ten the prime distribution error is at most x3 divided by 840 times log x3.
   The parent quantifies over every modulus from six to ten, so the two children cover it
   by splitting on whether the modulus is at most seven. -/

theorem Conjectures.Cuts.Cut1d68dd97247065b730ec1937
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (7 : ℕ) → (5 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → (5 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → (5 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h10 h5 hlt hcop hx3
  by_cases h7 : x1 ≤ 7
  · exact h₁ x1 x2 x3 h3 h7 h5 hlt hcop hx3
  · exact h₂ x1 x2 x3 (by omega) h10 h5 hlt hcop hx3
