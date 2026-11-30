import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2

-- child 1 zh: 有限小范围：起点不超过 200 时直接给出一个更大的孪生素数对。
-- child 1 en: Finite small range: up to 200, exhibit a larger twin-prime pair directly.
-- child 2 zh: 渐近质量下界：对充分大的起点，窄窗内 Mangoldt 质量超过任意给定的误差尺度。
-- child 2 en: Asymptotic mass lower bound: for large starts, the narrow-window Mangoldt mass beats any given error scale.
-- child 3 zh: 渐近误差上界：非孪生项的 Mangoldt 污染被 log 三次方除以根号 X 控制。
-- child 3 en: Asymptotic error upper bound: the non-twin Mangoldt contamination is controlled by log cubed over root X.

theorem Conjectures.Cuts.Cut2a3c59a0a23048f6f20d7b3e
    (h₁ : ∀ (x1 : ℕ), (20 : ℕ) < x1 → x1 ≤ (200 : ℕ) → ∃ (x3 : ℕ), x1 < x3 ∧ Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ)))
    (h₂ : ∀ (K : ℝ), ∀ (B : ℕ), (200 : ℕ) ≤ B → ∃ (X : ℕ), B < X ∧ K * (Real.log (2 + (X : ℝ)) ^ 3 / Real.sqrt (X : ℝ)) < ((Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X)).sum (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) / (X : ℝ))
    (h₃ : ∃ (C : ℝ), 0 < C ∧ ∀ (X : ℕ), 2 ≤ X → (((Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X)).filter (fun n => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2)))).sum (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) / (X : ℝ) ≤ C * (Real.log (2 + (X : ℝ)) ^ 3 / Real.sqrt (X : ℝ)))
    : (∀ (x1 : ℕ), (20 : ℕ) < x1 → ∃ (x3 : ℕ), x1 < x3 ∧ Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ))) := by
  intro x1 hx1
  by_cases hsmall : x1 ≤ 200
  · exact h₁ x1 hx1 hsmall
  · have hx200 : 200 ≤ x1 := by omega
    obtain ⟨C, hC, hE⟩ := h₃
    obtain ⟨X, hX, hlarge⟩ := h₂ C x1 hx200
    have hX2 : 2 ≤ X := by omega
    have hEX : (((Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X)).filter (fun n => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2)))).sum (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) / (X : ℝ) ≤ C * (Real.log (2 + (X : ℝ)) ^ 3 / Real.sqrt (X : ℝ)) := hE X hX2
    by_contra h
    have hfilter : ((Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X)).filter (fun n => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2))) = (Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X) := by
      apply Finset.filter_eq_self.mpr
      intro n hn hp
      have hnX : X < n := (Finset.mem_filter.mp hn).2.1
      exact h ⟨n, by omega, hp.1, hp.2⟩
    have hM : (((Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X)).filter (fun n => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2)))).sum (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) / (X : ℝ) = ((Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X)).sum (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) / (X : ℝ) := by
      rw [hfilter]
    linarith
