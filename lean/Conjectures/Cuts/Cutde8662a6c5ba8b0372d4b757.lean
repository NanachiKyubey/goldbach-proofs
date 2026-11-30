import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

-- child 1 zh: 小范围：存在常数与阈值，使满足前提且 x4 + x5 不超过 1000000 的每对 (x4, x5) 都满足结论。
-- child 1 en: Small range: there are constants and a threshold such that every pair (x4, x5)
-- satisfying the hypotheses with x4 + x5 at most 1000000 satisfies the conclusion.
-- child 2 zh: 大范围：存在常数与阈值，使满足前提且 x4 + x5 大于 1000000 的每对 (x4, x5) 都满足结论。
-- child 2 en: Large range: there are constants and a threshold such that every pair (x4, x5)
-- satisfying the hypotheses with x4 + x5 above 1000000 satisfies the conclusion.

theorem Conjectures.Cuts.Cutde8662a6c5ba8b0372d4b757
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → x4 + x5 ≤ (1000000 : ℕ) → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1)
    (h₂ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (1000000 : ℕ) < x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1) :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1) := by
  obtain ⟨a1, a2, ha1, ha2, a3, ha⟩ := h₁
  obtain ⟨b1, b2, hb1, hb2, b3, hb⟩ := h₂
  refine ⟨max a1 b1, max a2 b2, ?_, ?_, max a3 b3, ?_⟩
  · exact lt_of_lt_of_le ha1 (le_max_left a1 b1)
  · exact lt_of_lt_of_le ha2 (le_max_left a2 b2)
  · intro x4 x5 hpos hlt hcop hx3 hrad
    have hrad1 : (1 : ℝ) ≤ (↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) : ℝ) := by
      have h4 : 1 ≤ x4.primeFactors.prod id :=
        Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have h5 : 1 ≤ x5.primeFactors.prod id :=
        Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have h45 : 1 ≤ (x4 + x5).primeFactors.prod id :=
        Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have hnat : 1 ≤ x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id :=
        Nat.mul_le_mul (Nat.mul_le_mul h4 h5) h45
      exact Nat.cast_le (α := ℝ).mpr hnat
    by_cases hB : x4 + x5 ≤ (1000000 : ℕ)
    · have h := ha x4 x5 hpos hlt hcop (le_trans (le_max_left a3 b3) hx3) hB hrad
      have hp : (0 : ℝ) ≤ (↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) : ℝ) ^ a1 := Real.rpow_nonneg (Nat.cast_nonneg _) a1
      exact le_trans h (le_trans (mul_le_mul_of_nonneg_right (le_max_left a2 b2) hp)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hrad1 (le_max_left a1 b1))
          (le_trans (le_of_lt ha2) (le_max_left a2 b2))))
    · have h := hb x4 x5 hpos hlt hcop (le_trans (le_max_right a3 b3) hx3) (by omega) hrad
      have hp : (0 : ℝ) ≤ (↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) : ℝ) ^ b1 := Real.rpow_nonneg (Nat.cast_nonneg _) b1
      exact le_trans h (le_trans (mul_le_mul_of_nonneg_right (le_max_right a2 b2) hp)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hrad1 (le_max_right a1 b1))
          (le_trans (le_of_lt ha2) (le_max_left a2 b2))))
