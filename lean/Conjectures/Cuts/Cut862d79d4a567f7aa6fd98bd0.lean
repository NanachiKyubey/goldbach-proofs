import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2
import Conjectures.Cuts.Taskbb9b333fa3b5413980f0305e
import Conjectures.Cuts.Task8d2680d8c8dff61c69882864
import Conjectures.TwinPrimes.VanishingError

-- child 1 zh: 在每个充分晚的严格短窗中，平方自由二阶 Selberg 权的移位素数质量至少为 c X log X，其中 c 是固定正常数。
-- child 1 en: Every sufficiently late strict window has squarefree second Selberg mass at least c X log X for one fixed positive c.
-- child 2 zh: 对任意正误差，在无界的同一严格短窗上，带符号二阶 Selberg 质量至多为该误差乘 X log X。
-- child 2 en: On unbounded scales in the same strict window, the signed second Selberg mass is at most any prescribed positive multiple of X log X.

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut862d79d4a567f7aa6fd98bd0
    (hMass : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * (X : ℝ) * Real.log (X : ℝ) ≤
        ∑ n ∈ Finset.range (2 * X + 1) with X < n ∧ 50 * n < 51 * X,
          (ArithmeticFunction.moebius n : ℝ) ^ 2 *
            (ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) +
              ∑ d ∈ n.divisors,
                ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d)) *
            (if Nat.Prime (n + 2) then Real.log ((n : ℝ) + 2) else 0))
    (hParity : ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ X : ℕ, B < X ∧
      (∑ n ∈ Finset.range (2 * X + 1) with X < n ∧ 50 * n < 51 * X,
        (ArithmeticFunction.moebius n : ℝ) *
          (ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) +
            ∑ d ∈ n.divisors,
              ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d)) *
          (if Nat.Prime (n + 2) then Real.log ((n : ℝ) + 2) else 0))
        ≤ ε * (X : ℝ) * Real.log (X : ℝ)) :
    (∀ (x1 : ℝ) (x2 : ℕ), (200 : ℕ) ≤ x2 → ∃ (x4 : ℕ), x2 < x4 ∧ x1 * (Real.log ((2 : ℝ) + ↑x4) ^ (3 : ℕ) / √↑x4) < (∑ x5 ∈ Finset.range ((2 : ℕ) * x4 + (1 : ℕ)) with x4 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x4, ArithmeticFunction.vonMangoldt x5 * ArithmeticFunction.vonMangoldt (x5 + (2 : ℕ))) / ↑x4) := by
  classical
  obtain ⟨c, hc, N, hMass⟩ := hMass
  intro K B hB
  have hlim : Filter.Tendsto
      (fun X : ℕ => K * (Real.log (2 + (X : ℝ)) ^ 3 / Real.sqrt (X : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using Conjectures.TwinPrimes.VanishingError.const_mul K
  have hsmall : ∀ᶠ X : ℕ in Filter.atTop,
      K * (Real.log (2 + (X : ℝ)) ^ 3 / Real.sqrt (X : ℝ)) < c / 8 :=
    (tendsto_order.mp hlim).2 (c / 8) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨X, hX, hSigned⟩ := hParity (c / 2) (by positivity) (max B (max N N₁))
  have hBX : B < X := lt_of_le_of_lt (le_max_left _ _) hX
  have hNX : N ≤ X := by omega
  have hN₁X : N₁ ≤ X := by omega
  have hXtwo : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := by linarith
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  let w : Finset ℕ := (Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X)
  let L : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) +
    ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d)
  let t : ℕ → ℝ := fun n => if Nat.Prime (n + 2) then Real.log ((n : ℝ) + 2) else 0
  let A : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ) ^ 2 * L n * t n
  let D : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ) * L n * t n
  let v : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)
  let M : ℝ := ∑ n ∈ w, v n
  have hUnsigned : c * (X : ℝ) * Real.log (X : ℝ) ≤ ∑ n ∈ w, A n := hMass X hNX
  change (∑ n ∈ w, D n) ≤ c / 2 * (X : ℝ) * Real.log (X : ℝ) at hSigned
  have hGap : c / 2 * (X : ℝ) * Real.log (X : ℝ) ≤ ∑ n ∈ w, (A n - D n) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hIdentity (n : ℕ) :
      A n - D n = 2 * (if n.Prime then Real.log (n : ℝ) ^ 2 else 0) * t n := by
    dsimp only [A, D, L]
    rw [← sub_mul, Conjectures.Cuts.Task8d2680d8c8dff61c69882864 n,
      Conjectures.Cuts.Taskbb9b333fa3b5413980f0305e n]
    ring
  have hv (n : ℕ) : 0 ≤ v n :=
    mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      (ArithmeticFunction.vonMangoldt_nonneg (n := n + 2))
  have hPoint : ∀ n ∈ w, A n - D n ≤ 4 * Real.log (X : ℝ) * v n := by
    intro n hn
    rw [hIdentity]
    by_cases hp : n.Prime
    · by_cases hq : (n + 2).Prime
      · have hnR : (n : ℝ) ≤ 2 * (X : ℝ) := by
          exact_mod_cast (show n ≤ 2 * X from Nat.lt_succ_iff.mp
            (Finset.mem_range.mp (Finset.mem_filter.mp hn).1))
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hp.pos
        have hnSq : (n : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
        have hnLog : Real.log (n : ℝ) ≤ 2 * Real.log (X : ℝ) := by
          have hh := Real.log_le_log hnpos hnSq
          simpa only [Real.log_pow, Nat.cast_ofNat] using hh
        have hvLog : v n = Real.log (n : ℝ) * Real.log ((n : ℝ) + 2) := by
          simp only [v, ArithmeticFunction.vonMangoldt_apply_prime hp,
            ArithmeticFunction.vonMangoldt_apply_prime hq, Nat.cast_add, Nat.cast_ofNat]
        have hMul := mul_le_mul_of_nonneg_right hnLog (hv n)
        simp only [ite_eq_left hp, t, ite_eq_left hq]
        calc 2 * Real.log (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)
            = 2 * Real.log (n : ℝ) * v n := by rw [hvLog]; ring
          _ ≤ 4 * Real.log (X : ℝ) * v n := by nlinarith
      · simp only [t, ite_eq_right hq, mul_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) hLog.le) (hv n)
    · simp only [ite_eq_right hp, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) hLog.le) (hv n)
  have hUpper : (∑ n ∈ w, (A n - D n)) ≤ 4 * Real.log (X : ℝ) * M := by
    calc (∑ n ∈ w, (A n - D n)) ≤ ∑ n ∈ w, 4 * Real.log (X : ℝ) * v n :=
        Finset.sum_le_sum hPoint
      _ = 4 * Real.log (X : ℝ) * M := by rw [Finset.mul_sum]
  have hMul : Real.log (X : ℝ) * (c / 8 * (X : ℝ)) ≤ Real.log (X : ℝ) * M := by
    nlinarith [hGap.trans hUpper]
  have hLower : c / 8 ≤ M / (X : ℝ) :=
    (le_div_iff₀ hXpos).mpr (le_of_mul_le_mul_left hMul hLog)
  refine ⟨X, hBX, ?_⟩
  exact (hN₁ X hN₁X).trans_le hLower
