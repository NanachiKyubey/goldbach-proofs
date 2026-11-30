import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2

-- child 1 zh: 解析核心：在任意大的尺度上，右移二位的异素因子对质量超出素数平方质量的部分至多为平方根乘三次对数。
-- child 1 en: Analytic core: at arbitrarily large scales the shifted distinct-semiprime mass exceeds the prime-square mass by at most the square root of the scale times the cube of its logarithm.
-- child 2 zh: 范围门槛：平方根乘三次对数的误差最终被任意正的线性对数预算吸收，给出所有充分大尺度上的统一门槛。
-- child 2 en: Range threshold: the square-root times log-cubed error is eventually absorbed by every positive linear-log budget, yielding a uniform threshold for all sufficiently large scales.

theorem Conjectures.Cuts.Cut209046f9f5936f2334c8f355
    (h₁ : ∀ (B : ℕ), ∃ (n : ℕ), B < n ∧
      (∑ x3 ∈ Finset.range (n + (1 : ℕ)), (∑ x4 ∈ x3.divisors with Nat.Prime x4 ∧ Nat.Prime (x3 / x4) ∧ x4 ≠ x3 / x4, Real.log ↑x4 * Real.log ↑(x3 / x4)) * (if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ)))
      ≤ (∑ x4 ∈ Finset.range (n + (1 : ℕ)), (if Nat.Prime x4 then Real.log ↑x4 ^ (2 : ℕ) else (0 : ℝ)) * (if Nat.Prime (x4 + (2 : ℕ)) then Real.log (↑x4 + (2 : ℝ)) else (0 : ℝ)))
        + Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 : ℕ))
    (h₂ : ∀ (e : ℝ), 0 < e → ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
      Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 : ℕ) ≤ e * (n : ℝ) * Real.log (n : ℝ)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime (x1 + (2 : ℕ)) then Real.log (↑x1 + (2 : ℝ)) else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), (∑ x4 ∈ x3.divisors with Nat.Prime x4 ∧ Nat.Prime (x3 / x4) ∧ x4 ≠ x3 / x4, Real.log ↑x4 * Real.log ↑(x3 / x4)) * x1 x3; have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), (if Nat.Prime x4 then Real.log ↑x4 ^ (2 : ℕ) else (0 : ℝ)) * x1 x4; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ x2 x7 ≤ x3 x7 + x4 * ↑x7 * Real.log ↑x7) := by
  intro x1 x2 x3 e he B
  obtain ⟨N, hN⟩ := h₂ e he
  obtain ⟨n, hnB, hnle⟩ := h₁ (max B N)
  have hNB : N ≤ n := le_trans (le_max_right B N) (le_of_lt hnB)
  refine ⟨n, lt_of_le_of_lt (le_max_left B N) hnB, ?_⟩
  have h3 : (Real.log (n : ℝ)) ^ (3 : ℕ) = Real.log (n : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ) := by ring
  have hE : Real.sqrt (n : ℝ) * (Real.log (n : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ)) ≤ e * (n : ℝ) * Real.log (n : ℝ) := by
    rw [← h3]
    exact hN n hNB
  have hsplit : x2 n ≤ x3 n + Real.sqrt (n : ℝ) * (Real.log (n : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ)) := by
    rw [show Real.sqrt (n : ℝ) * (Real.log (n : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 : ℕ) from by rw [h3]]
    exact hnle
  linarith
