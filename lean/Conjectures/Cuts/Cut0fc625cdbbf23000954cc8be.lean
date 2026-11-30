import Mathlib

/- L-goldbach-cut-26b6cafdb6d41fa76cbd3c17, module Conjectures.Cuts.Cut0fc625cdbbf23000954cc8be.
   child 1 zh: 素数模数上，psi 误差不超过 x 除以 3360 与 log x 之积再减去 log x。
   child 1 en: For prime moduli the psi error stays under x over 3360 log x, minus log x.
   child 2 zh: 非素数的素数幂模数上，同一条误差界成立。
   child 2 en: For prime power moduli that are not prime the same error bound holds.
   child 3 zh: 至少含两个不同素因子的模数上，同一条误差界成立。
   child 3 en: For moduli with at least two distinct prime factors the same error bound holds.
   The three children follow the shape of the totient: m minus one for a prime, m minus m over p
   for a prime power, and the mixed case otherwise. They cover every odd modulus in the range. -/

theorem Conjectures.Cuts.Cut0fc625cdbbf23000954cc8be
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬ Nat.Prime x1 → (∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ x1 = p ^ k) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3)
    (h₃ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬ (∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ x1 = p ^ k) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) := by
  intro x1 x2 x3 h3 h51 hodd hlt hcop hx3
  by_cases hpp : ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ x1 = p ^ k
  · by_cases hp : Nat.Prime x1
    · exact h₁ x1 x2 x3 h3 h51 hodd hp hlt hcop hx3
    · exact h₂ x1 x2 x3 h3 h51 hodd hp hpp hlt hcop hx3
  · exact h₃ x1 x2 x3 h3 h51 hodd hpp hlt hcop hx3
