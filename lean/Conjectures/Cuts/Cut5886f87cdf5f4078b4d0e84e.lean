import Mathlib

-- Modulus split by arithmetic type: prime moduli and composite moduli use different explicit inputs.
-- child 1 zh: 模数为素数 3、5、7 时用整约剩余系的显式估计给出该尾段界。
-- child 1 en: The tail bound for the prime moduli 3, 5, 7, from reduced-residue explicit estimates.
-- child 2 zh: 模数为合数 4、6、8、9、10 时用各自的欧拉函数结构给出同一尾段界。
-- child 2 en: The same tail bound for the composite moduli 4, 6, 8, 9, 10, from their totient structure.

theorem Conjectures.Cuts.Cut5886f87cdf5f4078b4d0e84e
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x1.Prime → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ¬x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → ¬x1.Prime → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ¬x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ¬x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h10 ha hcop h8 hn
  by_cases hp : x1.Prime
  · exact h₁ x1 x2 x3 h3 h10 hp ha hcop h8 hn
  · exact h₂ x1 x2 x3 h3 h10 hp ha hcop h8 hn
