import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 存在正实数 C，使得在每个截点之外都能找到更大的尺度，使短窗内孪生素数对数加权和至少为 C·X；同时每个自然数作为整数非负。
-- child 1 en: There is a positive constant C such that beyond every cutoff there is a larger scale where the short-window twin-prime weight sum is at least C times that scale, together with a trivial integer nonnegativity fact.
-- child 2 zh: 每个自然数作为整数都大于 -1。
-- child 2 en: Every natural number is greater than -1 as an integer.

theorem Conjectures.Cuts.Cut7ca51dce257da4d28196b1da
  (h₁ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      (∀ n : ℕ, (0 : ℤ) ≤ (n : ℤ)) ∧
      ∀ (N : ℕ), ∃ (X : ℕ), N < X ∧
        C * (X : ℝ) ≤ ∑ x4 ∈ Finset.range ((2 : ℕ) * X + (1 : ℕ)),
          if X < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * X ∧ Nat.Prime x4 ∧
              Nat.Prime (x4 + (2 : ℕ)) then
            Real.log (x4 : ℝ) * Real.log ((x4 + (2 : ℕ) : ℕ) : ℝ)
          else (0 : ℝ))
  (h₂ : ∀ n : ℕ, (-1 : ℤ) < (n : ℤ)) :
  (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ↑x3 ≤ ∑ x4 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)), if x3 < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * x3 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)) then Real.log ↑x4 * Real.log ↑(x4 + (2 : ℕ)) else (0 : ℝ)) := by
  obtain ⟨C, hC, _, hbound⟩ := h₁
  exact ⟨C, hC, hbound⟩
