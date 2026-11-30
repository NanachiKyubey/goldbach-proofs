import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2

-- child 1 zh: 素数侧：加权 Mertens 和中只保留指标为素数的项时，其总和恒不为正。
-- child 1 en: Prime side: restricting the weighted Mertens sum to prime indices gives a nonpositive total.
-- child 2 zh: 合数侧：只保留指标非素数的项时，加权和由目标的 1000 倍控制。
-- child 2 en: Composite side: restricting to non-prime indices bounds the weighted sum by 1000 times the target.

theorem Conjectures.Cuts.Cut75baea10671097c4218ec29a
    (h₁ : ∀ X : ℕ,
      (∑ x3 ∈ (Finset.range (X + (1 : ℕ))).filter (fun x3 => Nat.Prime x3),
        ↑(ArithmeticFunction.moebius x3) * (ArithmeticFunction.vonMangoldt x3 * Real.log ↑x3 +
          ∑ x4 ∈ x3.divisors, ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x3 / x4)) *
          if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ)) ≤ 0)
    (h₂ : ∀ X : ℕ,
      (∑ x3 ∈ (Finset.range (X + (1 : ℕ))).filter (fun x3 => ¬ Nat.Prime x3),
        ↑(ArithmeticFunction.moebius x3) * (ArithmeticFunction.vonMangoldt x3 * Real.log ↑x3 +
          ∑ x4 ∈ x3.divisors, ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x3 / x4)) *
          if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ)) ≤ (1000 : ℝ) * ↑X) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), ↑(ArithmeticFunction.moebius x3) * (ArithmeticFunction.vonMangoldt x3 * Real.log ↑x3 + ∑ x4 ∈ x3.divisors, ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x3 / x4)) * if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ)) ≤ x1 * ↑x2) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro X
  let F : ℕ → ℝ := fun x3 =>
    ↑(ArithmeticFunction.moebius x3) * (ArithmeticFunction.vonMangoldt x3 * Real.log ↑x3 +
      ∑ x4 ∈ x3.divisors, ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x3 / x4)) *
      if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ)
  change (∑ x3 ∈ Finset.range (X + (1 : ℕ)), F x3) ≤ 1000 * ↑X
  have hsplit : (∑ x3 ∈ (Finset.range (X + (1 : ℕ))).filter (fun x3 => Nat.Prime x3), F x3) +
      (∑ x3 ∈ (Finset.range (X + (1 : ℕ))).filter (fun x3 => ¬ Nat.Prime x3), F x3) =
      (∑ x3 ∈ Finset.range (X + (1 : ℕ)), F x3) :=
    Finset.sum_filter_add_sum_filter_not (Finset.range (X + (1 : ℕ))) (fun x3 : ℕ => Nat.Prime x3) F
  have h1 : (∑ x3 ∈ (Finset.range (X + (1 : ℕ))).filter (fun x3 => Nat.Prime x3), F x3) ≤ 0 := h₁ X
  have h2 : (∑ x3 ∈ (Finset.range (X + (1 : ℕ))).filter (fun x3 => ¬ Nat.Prime x3), F x3) ≤ (1000 : ℝ) * ↑X := h₂ X
  linarith
