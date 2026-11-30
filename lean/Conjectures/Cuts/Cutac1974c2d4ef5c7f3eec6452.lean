import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient

-- child 1 zh: 3 ≤ q ≤ 15 且 x ≥ 10^12 时的算术级数 von Mangoldt 误差界
-- child 1 en: Arithmetic progression von Mangoldt error bound for 3 ≤ q ≤ 15 and x ≥ 10^12
-- child 2 zh: 16 ≤ q ≤ 30 且 x ≥ 10^12 时的算术级数 von Mangoldt 误差界
-- child 2 en: Arithmetic progression von Mangoldt error bound for 16 ≤ q ≤ 30 and x ≥ 10^12

theorem Conjectures.Cuts.Cutac1974c2d4ef5c7f3eec6452
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (16 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h30 hlt hcop hx
  by_cases hq : x1 ≤ 15
  · exact h₁ x1 x2 x3 h3 hq hlt hcop hx
  · exact h₂ x1 x2 x3 (by omega) h30 hlt hcop hx
