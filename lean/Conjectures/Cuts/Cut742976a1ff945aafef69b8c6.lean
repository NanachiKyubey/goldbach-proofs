import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2

-- child 1 zh: 加权和存在线性上界（上侧）。
-- child 1 en: The weighted sum admits a linear upper bound.
-- child 2 zh: 加权和存在线性下界（下侧）。
-- child 2 en: The weighted sum admits a linear lower bound.
theorem Conjectures.Cuts.Cut742976a1ff945aafef69b8c6
    (h₁ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (∑ x3 ∈ Finset.range (X + (1 : ℕ)),
        ↑(ArithmeticFunction.moebius x3) *
          (ArithmeticFunction.vonMangoldt x3 * Real.log ↑x3 +
            ∑ x4 ∈ x3.divisors,
              ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x3 / x4)) *
          if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ))
        ≤ C * ↑X)
    (h₂ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      -C * ↑X ≤
      (∑ x3 ∈ Finset.range (X + (1 : ℕ)),
        ↑(ArithmeticFunction.moebius x3) *
          (ArithmeticFunction.vonMangoldt x3 * Real.log ↑x3 +
            ∑ x4 ∈ x3.divisors,
              ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x3 / x4)) *
          if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ))) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ),
      |∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), ↑(ArithmeticFunction.moebius x3) *
        (ArithmeticFunction.vonMangoldt x3 * Real.log ↑x3 + ∑ x4 ∈ x3.divisors,
          ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x3 / x4)) *
        if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ)| ≤ x1 * ↑x2 := by
  obtain ⟨C1, hC1, hUp⟩ := h₁
  obtain ⟨C2, hC2, hLo⟩ := h₂
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
  intro X
  apply abs_le.mpr
  constructor
  · have hx : (0 : ℝ) ≤ ↑X := by exact_mod_cast Nat.zero_le X
    nlinarith [hLo X, le_max_right C1 C2]
  · have hx : (0 : ℝ) ≤ ↑X := by exact_mod_cast Nat.zero_le X
    nlinarith [hUp X, le_max_left C1 C2]