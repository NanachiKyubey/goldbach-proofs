import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

-- child 1 zh: 小和：存在指数 x1 > 1 与常数 x2 > 0，使所有满足前提且 x4 + x5 不超过 1000000 的情形
-- 都满足乘性弱 abc 界。
-- child 1 en: Small sum: there are an exponent x1 > 1 and a constant x2 > 0 such that every pair satisfying
-- the hypotheses with x4 + x5 at most 1000000 satisfies the multiplicative weak abc bound.
-- child 2 zh: 大和：存在指数 x1 > 1 与常数 x2 > 0，使所有满足前提且 x4 + x5 大于 1000000 的情形
-- 都满足乘性弱 abc 界。
-- child 2 en: Large sum: there are an exponent x1 > 1 and a constant x2 > 0 such that every pair satisfying
-- the hypotheses with x4 + x5 above 1000000 satisfies the multiplicative weak abc bound.

theorem Conjectures.Cuts.Cutd70bdd778c729c205e9a394d
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 → x4 + x5 ≤ (1000000 : ℕ) → ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1)
    (h₂ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 → (1000000 : ℕ) < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1) :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1) := by
  obtain ⟨A1, B1, hA1, hB1, M1, h1⟩ := h₁
  obtain ⟨A2, B2, hA2, hB2, M2, h2⟩ := h₂
  refine ⟨max A1 A2, max B1 B2, lt_of_lt_of_le hA1 (le_max_left A1 A2),
    lt_of_lt_of_le hB1 (le_max_left B1 B2), max M1 M2, ?_⟩
  intro x4 x5 hx4 hlt hcop hM hrad
  have hrad1 : (1 : ℝ) ≤ (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) := by
    exact_mod_cast Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  by_cases hB : x4 + x5 ≤ (1000000 : ℕ)
  · have h := h1 x4 x5 hx4 hlt hcop (le_trans (le_max_left M1 M2) hM) hrad hB
    have hexp : (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ A1 ≤ (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ (max A1 A2) :=
      Real.rpow_le_rpow_of_exponent_le hrad1 (le_max_left A1 A2)
    have hmul : B1 * (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ A1 ≤ max B1 B2 * (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ (max A1 A2) :=
      mul_le_mul (le_max_left B1 B2) hexp (by positivity)
        (le_trans (le_of_lt hB1) (le_max_left B1 B2))
    exact le_trans h hmul
  · have h := h2 x4 x5 hx4 hlt hcop (le_trans (le_max_right M1 M2) hM) hrad (by omega)
    have hexp : (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ A2 ≤ (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ (max A1 A2) :=
      Real.rpow_le_rpow_of_exponent_le hrad1 (le_max_right A1 A2)
    have hmul : B2 * (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ A2 ≤ max B1 B2 * (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ (max A1 A2) :=
      mul_le_mul (le_max_right B1 B2) hexp (by positivity)
        (le_trans (le_of_lt hB2) (le_max_right B1 B2))
    exact le_trans h hmul
