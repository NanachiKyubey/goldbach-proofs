import Mathlib

-- Modulus split of the progression psi error bound on the low segment.
-- The moduli up to 15 sit in the range of the published tables, the rest up to 105 need one more zero window.
-- child 1 zh: 在模数 3 到 15 上给出该低段的进度误差上界，可用已发表表格分段核验。
-- child 1 en: The progression error bound on the low segment for moduli from 3 to 15, from published tables.
-- child 2 zh: 在模数 15 到 105 上给出同一上界，需要多一个零点窗口。
-- child 2 en: The same bound for moduli from 15 to 105, needing one further zero window.

theorem Conjectures.Cuts.Cut09abce2136b3c79a870900fb
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (15 : ℕ) ≤ x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 h3 h105 hlt hcop h8 h9
  by_cases hq : x1 ≤ (15 : ℕ)
  · exact h₁ x1 x2 x3 h3 h105 hq hlt hcop h8 h9
  · push Not at hq
    exact h₂ x1 x2 x3 h3 h105 (le_of_lt hq) hlt hcop h8 h9
