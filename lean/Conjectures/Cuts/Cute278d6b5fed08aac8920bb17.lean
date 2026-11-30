import Mathlib

-- Modulus split of the small-moduli BMOR psi error bound.
-- The tiny moduli up to 15 are within reach of the published tables, the remaining moduli up to 30
-- need one extra zero window; the two blocks are pasted by comparing the modulus with 15.
-- child 1 zh: 在模数 3 到 15 上给出该单侧误差上界，可用已发表表格分段核验。
-- child 1 en: The one-sided error bound for moduli from 3 to 15, reachable from published tables.
-- child 2 zh: 在模数 15 到 30 上给出同一上界，需要多一个零点窗口。
-- child 2 en: The same bound for moduli from 15 to 30, needing one further zero window.

theorem Conjectures.Cuts.Cute278d6b5fed08aac8920bb17
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (15 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hlt hcop h8
  by_cases hq : x1 ≤ (15 : ℕ)
  · exact h₁ x1 x2 x3 h3 h105 hq hlt hcop h8
  · push Not at hq
    exact h₂ x1 x2 x3 (le_of_lt hq) h105 h30 hlt hcop h8
