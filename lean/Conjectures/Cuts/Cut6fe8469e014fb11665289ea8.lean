import Mathlib

/- L-goldbach-cut-c28af1d91279e1358a0e7865, module Conjectures.Cuts.Cut6fe8469e014fb11665289ea8.
   child 1 zh: 素数奇模数（取值于 3 至 52）上，算术级数 psi 误差不超过 4 倍平方根。
   child 1 en: For prime odd moduli between three and fifty-two the progression psi error is at most four square roots.
   child 2 zh: 合数奇模数（取值于 3 至 52）上，算术级数 psi 误差不超过 4 倍平方根。
   child 2 en: For composite odd moduli between three and fifty-two the progression psi error is at most four square roots.
   The two children separate the odd moduli in the parent range by primality, which is the
   structural distinction that decides whether the reduced classes form a full unit group. -/

theorem Conjectures.Cuts.Cut6fe8469e014fb11665289ea8
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬ Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) := by
  intro x1 x2 x3 h3 h52 hodd hlt hcop hx3a hx3b
  by_cases hp : Nat.Prime x1
  · exact h₁ x1 x2 x3 h3 h52 hodd hp hlt hcop hx3a hx3b
  · exact h₂ x1 x2 x3 h3 h52 hodd hp hlt hcop hx3a hx3b
