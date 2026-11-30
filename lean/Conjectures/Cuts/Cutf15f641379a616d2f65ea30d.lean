import Mathlib

-- child 1 zh: 偶指数情形：拆题父题中指数 x3 取偶数值时的同一结论。
-- child 1 en: Even-exponent case: the parent's conclusion for the exponent x3 even.
-- child 2 zh: 非偶指数情形：拆题父题中指数 x3 取非偶数值时的同一结论。
-- child 2 en: Non-even-exponent case: the parent's conclusion for the exponent x3 not even.
-- child 3 zh: 初等转移：x1 > exp 100 时 log x1 > 100。
-- child 3 en: Elementary transfer: x1 > exp 100 implies log x1 > 100.
-- child 4 zh: 素数幂对数正性：素数 p 的任意正次幂的对数为正。
-- child 4 en: Prime-power log positivity: a positive power of a prime has positive log.
theorem Conjectures.Cuts.Cutf15f641379a616d2f65ea30d
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), Even x3 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (x3 + (1 : ℕ)))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ¬Even x3 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (x3 + (1 : ℕ)))
    (h₃ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (100 : ℝ) < Real.log x1)
    (h₄ : ∀ (x1 x2 : ℕ), Nat.Prime x1 → (0 : ℕ) < x2 → (0 : ℝ) < Real.log (↑(x1 ^ x2) : ℝ)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (x3 + (1 : ℕ))) := by
  intro x1 hx1 x3
  by_cases h : Even x3
  · exact h₁ x1 hx1 x3 h
  · exact h₂ x1 hx1 x3 h
