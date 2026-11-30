import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

-- child 1 zh: 小和：存在常数，使所有满足前提且 x2 + x3 不超过 1000000 的情形都满足结论不等式。
-- child 1 en: Small sum: there is a constant such that every pair satisfying the hypotheses with
-- x2 + x3 at most 1000000 satisfies the conclusion inequality.
-- child 2 zh: 大和：存在常数，使所有满足前提且 x2 + x3 大于 1000000 的情形都满足结论不等式。
-- child 2 en: Large sum: there is a constant such that every pair satisfying the hypotheses with
-- x2 + x3 above 1000000 satisfies the conclusion inequality.

theorem Conjectures.Cuts.Cutb7f9e88b36e9c3a17c89e12c
    (h₁ : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → x2 + x3 ≤ (1000000 : ℕ) → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1)
    (h₂ : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) :
    (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) := by
  obtain ⟨N1, h1⟩ := h₁
  obtain ⟨N2, h2⟩ := h₂
  refine ⟨max N1 N2, ?_⟩
  intro x2 x3 hx2 hx3 hcop h7 h8
  have hN1 : N1 ≤ max N1 N2 := le_max_left N1 N2
  have hN2 : N2 ≤ max N1 N2 := le_max_right N1 N2
  by_cases hB : x2 + x3 ≤ (1000000 : ℕ)
  · have h := h1 x2 x3 hx2 hx3 hcop h7 h8 hB
    linarith
  · have h := h2 x2 x3 hx2 hx3 hcop h7 h8 (by omega)
    linarith
