import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2

-- child 1 zh: 对合预处理：异素因子半素数和等于较小因子部分和的两倍。
-- child 1 en: Involution preprocessing: the distinct-prime semiprime divisor sum equals twice the smaller-factor half sum.
-- child 2 zh: 解析核心：把半数和写成较小因子形式后，带 twin 权的和式最终不超过对角和加任意正数倍 XlogX。
-- child 2 en: Analytic core: in the smaller-factor form, the twin-weighted sum is eventually at most the diagonal mass plus any positive multiple of XlogX.

theorem Conjectures.Cuts.Cut40a6fcb88c3ae0a3e511e36f
    (h₁ : ∀ n : ℕ,
      (∑ x4 ∈ n.divisors with Nat.Prime x4 ∧ Nat.Prime (n / x4) ∧ x4 ≠ n / x4,
        Real.log ↑x4 * Real.log ↑(n / x4)) =
      2 * (∑ x4 ∈ n.divisors with Nat.Prime x4 ∧ Nat.Prime (n / x4) ∧ x4 < n / x4,
        Real.log ↑x4 * Real.log ↑(n / x4)))
    (h₂ : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (∑ x3 ∈ Finset.range (X + (1 : ℕ)),
        (2 * (∑ x4 ∈ x3.divisors with Nat.Prime x4 ∧ Nat.Prime (x3 / x4) ∧ x4 < x3 / x4,
          Real.log ↑x4 * Real.log ↑(x3 / x4))) *
          (if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ))) ≤
      (∑ x4 ∈ Finset.range (X + (1 : ℕ)),
        (if Nat.Prime x4 then Real.log ↑x4 ^ (2 : ℕ) else (0 : ℝ)) *
          (if Nat.Prime (x4 + (2 : ℕ)) then Real.log (↑x4 + (2 : ℝ)) else (0 : ℝ))) +
        e * ↑X * Real.log ↑X) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime (x1 + (2 : ℕ)) then Real.log (↑x1 + (2 : ℝ)) else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), (∑ x4 ∈ x3.divisors with Nat.Prime x4 ∧ Nat.Prime (x3 / x4) ∧ x4 ≠ x3 / x4, Real.log ↑x4 * Real.log ↑(x3 / x4)) * x1 x3; have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), (if Nat.Prime x4 then Real.log ↑x4 ^ (2 : ℕ) else (0 : ℝ)) * x1 x4; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ x2 x7 ≤ x3 x7 + x4 * ↑x7 * Real.log ↑x7) := by
  intro x1 x2 x3 e he B
  obtain ⟨N, hN⟩ := h₂ e he
  refine ⟨max B N + 1, by omega, ?_⟩
  have hNX : N ≤ max B N + 1 := by omega
  have h := hN (max B N + 1) hNX
  change
    (∑ x3 ∈ Finset.range (max B N + 1 + (1 : ℕ)),
      (∑ x4 ∈ x3.divisors with Nat.Prime x4 ∧ Nat.Prime (x3 / x4) ∧ x4 ≠ x3 / x4,
        Real.log ↑x4 * Real.log ↑(x3 / x4)) *
        (if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ))) ≤
    (∑ x4 ∈ Finset.range (max B N + 1 + (1 : ℕ)),
      (if Nat.Prime x4 then Real.log ↑x4 ^ (2 : ℕ) else (0 : ℝ)) *
        (if Nat.Prime (x4 + (2 : ℕ)) then Real.log (↑x4 + (2 : ℝ)) else (0 : ℝ))) +
      e * ↑(max B N + 1) * Real.log ↑(max B N + 1)
  simpa only [h₁] using h
