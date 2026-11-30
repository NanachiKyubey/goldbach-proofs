import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/- The centered von Mangoldt increment includes all prime powers. Removing
the higher powers recovers the prime-only increment. The weighted square
inequality uses a factor of 101 over 100 on the von Mangoldt budget and 101
on the higher-power budget. Both budgets here are second moments. -/

open MeasureTheory

-- child 1 zh: 在黎曼假设下估计含全部冯曼戈尔特权重的中心化短区间二阶矩，单对数预算的系数取二点五。
-- child 1 en: Under the Riemann hypothesis bound the centered von Mangoldt window moment with coefficient five halves and one logarithm.
-- child 2 zh: 无条件估计非素数的冯曼戈尔特权重在同一滑动区间内的二阶矩，单对数预算的系数为四千分之一。
-- child 2 en: Bound the uncentered second moment of the higher prime power window with coefficient one over four thousand, independently of RH.

theorem Conjectures.Cuts.Cut2415bbeb8170771566a6cac5
    (hPsi : RiemannHypothesis → ∀ x d : ℝ, (10 : ℝ)^13 ≤ x → 0 < d →
      d ≤ 1 / (10 : ℝ)^13 → 1 < d * x →
      (∫ y in (1 : ℝ)..x, (Chebyshev.psi ((1+d)*y) - Chebyshev.psi y - d*y)^2) ≤
        (5/2 : ℝ) * d * Real.log ((20001/10000 : ℝ) / d) * x^2)
    (hPowers : ∀ x d : ℝ, (10 : ℝ)^13 ≤ x → 0 < d →
      d ≤ 1 / (10 : ℝ)^13 → 1 < d * x →
      let R := fun t : ℝ =>
        ∑ n ∈ (Finset.Ioc 0 ⌊t⌋₊).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n
      (∫ y in (1 : ℝ)..x, (R ((1+d)*y) - R y)^2) ≤
        (1/4000 : ℝ) * d * Real.log ((20001/10000 : ℝ) / d) * x^2) :
    RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ) := by
  intro rh x d hx hd hcap hlong
  have local_moment_two {f : ℝ → ℝ} (hf : Monotone f) (hf0 : ∀ t, 0 ≤ f t)
      (a b : ℝ) : MemLp f 2 (volume.restrict (Set.uIoc a b)) := by
    have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable
    have hsq : Monotone (fun y => f y ^ 2) := by
      intro u v huv
      exact pow_le_pow_left₀ (hf0 u) (hf huv) 2
    have hisq : IntervalIntegrable (fun y => f y ^ 2) volume a b := hsq.intervalIntegrable
    exact (memLp_two_iff_integrable_sq hfi.aestronglyMeasurable_restrict_uIoc).mpr hisq.def'

  have window_moment_two {f : ℝ → ℝ} (hf : Monotone f) (hf0 : ∀ t, 0 ≤ f t)
      (x d : ℝ) (hd : 0 < d) :
      MemLp (fun y => f ((1+d)*y) - f y - d*y) 2 (volume.restrict (Set.uIoc 1 x)) := by
    have hdil : Monotone (fun y : ℝ => f ((1+d)*y)) :=
      fun _ _ hh => hf (mul_le_mul_of_nonneg_left hh (by linarith))
    have hscaled := local_moment_two hdil (fun t => hf0 ((1+d)*t)) 1 x
    have hlin : Continuous (fun y : ℝ => d*y) := continuous_const.mul continuous_id
    have hlin2 : IntervalIntegrable (fun y : ℝ => (d*y)^2) volume 1 x :=
      (hlin.pow 2).intervalIntegrable 1 x
    have hlinear := (memLp_two_iff_integrable_sq hlin.aestronglyMeasurable).mpr hlin2.def'
    exact (hscaled.sub (local_moment_two hf hf0 1 x)).sub hlinear

  let highPowers (t : ℝ) : ℝ :=
    ∑ n ∈ (Finset.Ioc 0 ⌊t⌋₊).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n

  have psi_decomposition (t : ℝ) :
      Chebyshev.psi t = Chebyshev.theta t + highPowers t := by
    classical
    dsimp only [Chebyshev.psi, Chebyshev.theta, highPowers]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊t⌋₊) Nat.Prime ArithmeticFunction.vonMangoldt]
    apply congrArg (fun z : ℝ => z + _)
    exact Finset.sum_congr rfl fun n hn =>
      ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2
  let T (y : ℝ) := Chebyshev.theta ((1+d)*y) - Chebyshev.theta y - d*y
  let P (y : ℝ) := Chebyshev.psi ((1+d)*y) - Chebyshev.psi y - d*y
  let R (y : ℝ) := highPowers ((1+d)*y) - highPowers y
  let B := d * Real.log ((20001/10000 : ℝ) / d) * x^2
  have split_error (y : ℝ) : T y = P y - R y := by
    dsimp [T, P, R]
    rw [psi_decomposition ((1+d)*y), psi_decomposition y]
    ring
  have pBound : (∫ y in (1 : ℝ)..x, P y ^ 2) ≤ (5/2 : ℝ) * B := by
    simpa only [P, B, mul_assoc] using hPsi rh x d hx hd hcap hlong
  have rBound : (∫ y in (1 : ℝ)..x, R y ^ 2) ≤ (1/4000 : ℝ) * B := by
    simpa only [R, highPowers, B, mul_assoc] using hPowers x d hx hd hcap hlong
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog : 0 ≤ Real.log ((20001/10000 : ℝ) / d) :=
    Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hd.le hlog) (sq_nonneg x)
  have hPm : MemLp P 2 (volume.restrict (Set.uIoc 1 x)) :=
    window_moment_two Chebyshev.psi_mono Chebyshev.psi_nonneg x d hd
  have hTm : MemLp T 2 (volume.restrict (Set.uIoc 1 x)) :=
    window_moment_two Chebyshev.theta_mono Chebyshev.theta_nonneg x d hd
  have herr : R = P - T := by
    funext y
    change R y = P y - T y
    rw [split_error]
    ring
  have hRm : MemLp R 2 (volume.restrict (Set.uIoc 1 x)) := herr ▸ hPm.sub hTm
  have hP := intervalIntegrable_iff.mpr hPm.integrable_sq
  have hT := intervalIntegrable_iff.mpr hTm.integrable_sq
  have hR := intervalIntegrable_iff.mpr hRm.integrable_sq
  change (∫ y in (1 : ℝ)..x, T y ^ 2) ≤ _
  calc
    _ ≤ ∫ y in (1 : ℝ)..x, (101/100 : ℝ) * (P y)^2 + 101 * (R y)^2 := by
      apply intervalIntegral.integral_mono_on hx1 hT ((hP.const_mul _).add (hR.const_mul _))
      intro y _
      rw [split_error]
      nlinarith [sq_nonneg (P y + 100 * R y)]
    _ = (101/100 : ℝ) * (∫ y in (1 : ℝ)..x, (P y)^2) +
        101 * (∫ y in (1 : ℝ)..x, (R y)^2) := by
      rw [intervalIntegral.integral_add (hP.const_mul _) (hR.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (25571/10000 : ℝ) * B := by linarith
    _ = _ := by dsimp [B]; ring
