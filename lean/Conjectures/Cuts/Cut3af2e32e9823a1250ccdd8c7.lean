import Mathlib

-- Parent: L-goldbach-cut-dcf35a601603ee5df7dc8828 (RH Selberg theta second moment on [10^13, 10^19]).
-- Obstacle: explicit zero-pair formulas act on Chebyshev psi rather than theta.
-- We isolate the unconditional elementary L2 prime-power correction (psi - theta) from the RH
-- second moment for psi, resolving the budget loss and integrability gaps noted in Discussion #6161
-- (NaloxoneE-Lab) via an asymmetric Young inequality (801/800 and 801) and monotonicity.

-- child 1 zh: 对 10^13 ≤ x ≤ 10^19 与 0 < δ ≤ 10^-13，素数幂余项 ψ(t) - θ(t) 的短区间差分在 [1, x] 上的平方积分无条件不超过 400 δ x √x（初等，不依赖 RH）。
-- child 1 en: Unconditionally for 10^13 <= x <= 10^19 and 0 < delta <= 10^-13, the L2 short-interval energy on [1, x] of the prime-power remainder psi - theta is at most 400 * delta * x * sqrt x (elementary, no RH).
-- child 2 zh: 在 RH 下，对 10^13 ≤ x ≤ 10^19、0 < δ ≤ 10^-13 且 1 < δ x，切比雪夫 ψ 函数的短区间方差满足常数为 51/20 的单对数二阶矩上界。
-- child 2 en: Under RH, for 10^13 <= x <= 10^19, 0 < delta <= 10^-13, and 1 < delta * x, the short-interval variance of Chebyshev psi obeys the single-log second-moment bound with constant 51/20.

open MeasureTheory

theorem Conjectures.Cuts.Cut3af2e32e9823a1250ccdd8c7
    (hPrimePower : ∀ (x δ : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      (0 : ℝ) < δ → δ ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) →
      ∫ (y : ℝ) in (1 : ℝ)..x,
        ((Chebyshev.psi (((1 : ℝ) + δ) * y) - Chebyshev.theta (((1 : ℝ) + δ) * y)) -
          (Chebyshev.psi y - Chebyshev.theta y)) ^ (2 : ℕ) ≤
        (400 : ℝ) * δ * x * √x)
    (hPsi : RiemannHypothesis → ∀ (x δ : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      (0 : ℝ) < δ → δ ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < δ * x →
      ∫ (y : ℝ) in (1 : ℝ)..x,
        (Chebyshev.psi (((1 : ℝ) + δ) * y) - Chebyshev.psi y - δ * y) ^ (2 : ℕ) ≤
        (51 / 20 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ (2 : ℕ)) :
    (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x9 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x9) - Chebyshev.theta x9 - x3 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)) := by
  have monotone_sq_intervalIntegrable :
      ∀ {a b : ℝ}, a ≤ b → ∀ (h1 h2 : ℝ → ℝ), Monotone h1 → Monotone h2 → ∀ c : ℝ,
        IntervalIntegrable (fun y : ℝ => (h1 y - h2 y - c * y) ^ 2) volume a b := by
    intro a b hab h1 h2 hm1 hm2 c
    have hf1 : AEStronglyMeasurable h1 (volume.restrict (Set.Icc a b)) :=
      hm1.measurable.aestronglyMeasurable
    have hf2 : AEStronglyMeasurable h2 (volume.restrict (Set.Icc a b)) :=
      hm2.measurable.aestronglyMeasurable
    have hfl : AEStronglyMeasurable (fun y : ℝ => c * y) (volume.restrict (Set.Icc a b)) :=
      (continuous_const.mul continuous_id).measurable.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun y : ℝ => (h1 y - h2 y - c * y) ^ 2)
        (volume.restrict (Set.Icc a b)) :=
      ((hf1.sub hf2).sub hfl).pow 2
    set M : ℝ := (max |h1 a| |h1 b| + max |h2 a| |h2 b| + |c| * max |a| |b|) ^ 2
    have hbound : ∀ y ∈ Set.Icc a b, ‖(h1 y - h2 y - c * y) ^ 2‖ ≤ M := by
      intro y hy
      have h1b : |h1 y| ≤ max |h1 a| |h1 b| := by
        have hlo := hm1 hy.1
        have hhi := hm1 hy.2
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (h1 a)]),
          le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))⟩
      have h2b : |h2 y| ≤ max |h2 a| |h2 b| := by
        have hlo := hm2 hy.1
        have hhi := hm2 hy.2
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (h2 a)]),
          le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))⟩
      have hyb : |y| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le a, hy.1]),
          le_trans hy.2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
      have hdiff : |h1 y - h2 y - c * y| ≤ max |h1 a| |h1 b| + max |h2 a| |h2 b| + |c| * max |a| |b| := by
        calc |h1 y - h2 y - c * y|
            ≤ |h1 y - h2 y| + |c * y| := abs_sub _ _
          _ ≤ |h1 y| + |h2 y| + |c| * |y| := by
              gcongr
              · exact abs_sub _ _
              · rw [abs_mul]
          _ ≤ max |h1 a| |h1 b| + max |h2 a| |h2 b| + |c| * max |a| |b| := by gcongr
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hint : IntegrableOn (fun y : ℝ => (h1 y - h2 y - c * y) ^ 2) (Set.Icc a b) volume :=
      IntegrableOn.of_bound measure_Icc_lt_top hmeas M
        ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hbound))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint
  have psi_sub_theta_mono : Monotone (fun t : ℝ => Chebyshev.psi t - Chebyshev.theta t) := by
    intro a b hab
    dsimp only
    have hsub : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x =
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n -
          if Nat.Prime n then Real.log (n : ℝ) else 0) := by
      intro x
      rw [Chebyshev.psi, Chebyshev.theta, Finset.sum_filter, Finset.sum_sub_distrib]
    rw [hsub a, hsub b]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab))
    intro n _ _
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
    · rw [sub_zero]
      exact ArithmeticFunction.vonMangoldt_nonneg
  intro hRH x δ hxlo hxhi hδpos hδhi hδx
  have h1x : (1 : ℝ) ≤ x := le_trans (by norm_num) hxlo
  have h1d : (0 : ℝ) ≤ 1 + δ := by linarith
  have hth_scale : Monotone (fun y : ℝ => Chebyshev.theta ((1 + δ) * y)) :=
    Chebyshev.theta_mono.comp (monotone_mul_left_of_nonneg h1d)
  have hpsi_scale : Monotone (fun y : ℝ => Chebyshev.psi ((1 + δ) * y)) :=
    Chebyshev.psi_mono.comp (monotone_mul_left_of_nonneg h1d)
  have hR_scale : Monotone (fun y : ℝ => Chebyshev.psi ((1 + δ) * y) - Chebyshev.theta ((1 + δ) * y)) :=
    psi_sub_theta_mono.comp (monotone_mul_left_of_nonneg h1d)
  let f : ℝ → ℝ := fun y => Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y
  let g : ℝ → ℝ := fun y =>
    (Chebyshev.psi ((1 + δ) * y) - Chebyshev.theta ((1 + δ) * y)) -
      (Chebyshev.psi y - Chebyshev.theta y)
  have hint_th : IntervalIntegrable
      (fun y : ℝ => (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y) ^ 2) volume 1 x :=
    monotone_sq_intervalIntegrable h1x _ _ hth_scale Chebyshev.theta_mono δ
  have hint_f : IntervalIntegrable (fun y : ℝ => (f y) ^ 2) volume 1 x :=
    monotone_sq_intervalIntegrable h1x _ _ hpsi_scale Chebyshev.psi_mono δ
  have hint_g : IntervalIntegrable (fun y : ℝ => (g y) ^ 2) volume 1 x := by
    simpa [g] using monotone_sq_intervalIntegrable h1x _ _ hR_scale psi_sub_theta_mono 0
  have hpt : ∀ y : ℝ,
      (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y) ^ 2 ≤
        (801 / 800 : ℝ) * (f y) ^ 2 + (801 : ℝ) * (g y) ^ 2 := by
    intro y
    have hfg : Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y = f y - g y := by
      simp only [f, g]; ring
    rw [hfg]
    nlinarith [sq_nonneg (f y + 800 * g y)]
  have hmono :
      (∫ y in (1 : ℝ)..x, (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y) ^ 2) ≤
        ∫ y in (1 : ℝ)..x, ((801 / 800 : ℝ) * (f y) ^ 2 + (801 : ℝ) * (g y) ^ 2) :=
    intervalIntegral.integral_mono_on h1x hint_th
      ((hint_f.const_mul _).add (hint_g.const_mul _)) (fun y _ => hpt y)
  have hsplit :
      (∫ y in (1 : ℝ)..x, ((801 / 800 : ℝ) * (f y) ^ 2 + (801 : ℝ) * (g y) ^ 2)) =
        (801 / 800 : ℝ) * (∫ y in (1 : ℝ)..x, (f y) ^ 2) +
          (801 : ℝ) * (∫ y in (1 : ℝ)..x, (g y) ^ 2) := by
    rw [intervalIntegral.integral_add (hint_f.const_mul _) (hint_g.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hbp := hPsi hRH x δ hxlo hxhi hδpos hδhi hδx
  have hbr := hPrimePower x δ hxlo hxhi hδpos hδhi
  have hsqrt : (3000000 : ℝ) ≤ √x := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3000000 by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num at hxlo ⊢; linarith)
  have hlog : (30 : ℝ) ≤ Real.log ((20001 / 10000 : ℝ) / δ) := by
    have harg : (20001 / 10000 : ℝ) * (10 : ℝ) ^ (13 : ℕ) ≤ (20001 / 10000 : ℝ) / δ := by
      rw [le_div_iff₀ hδpos]
      have h1 : δ * (10 : ℝ) ^ (13 : ℕ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hδhi (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ))
        simpa [one_div_mul_cancel (by positivity : (10 : ℝ) ^ (13 : ℕ) ≠ 0)] using this
      nlinarith
    have hexp30 : Real.exp 30 ≤ (20001 / 10000 : ℝ) * (10 : ℝ) ^ (13 : ℕ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h30 : Real.exp 30 = Real.exp 1 ^ (30 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h30]
      have hp : Real.exp 1 ^ (30 : ℕ) ≤ (2.72 : ℝ) ^ (30 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 30
      have hnum : (2.72 : ℝ) ^ (30 : ℕ) ≤ (20001 / 10000 : ℝ) * (10 : ℝ) ^ (13 : ℕ) := by norm_num
      exact le_trans hp hnum
    have hexple : Real.exp 30 ≤ (20001 / 10000 : ℝ) / δ := le_trans hexp30 harg
    rw [← Real.log_exp 30]
    exact Real.log_le_log (Real.exp_pos 30) hexple
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hxlo
  have hsq_id : √x * √x = x := Real.mul_self_sqrt hxpos.le
  have hrem : (801 : ℝ) * (400 * δ * x * √x) ≤
      (313 / 80000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ 2 := by
    have hcoeff : (320400 : ℝ) ≤ (313 / 80000 : ℝ) * Real.log ((20001 / 10000 : ℝ) / δ) * √x := by
      have : (313 / 80000 : ℝ) * 30 * 3000000 ≤
          (313 / 80000 : ℝ) * Real.log ((20001 / 10000 : ℝ) / δ) * √x := by
        have h1 : (313 / 80000 : ℝ) * 30 ≤ (313 / 80000 : ℝ) * Real.log ((20001 / 10000 : ℝ) / δ) :=
          mul_le_mul_of_nonneg_left hlog (by norm_num)
        exact mul_le_mul h1 hsqrt (by norm_num) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : (0 : ℝ) ≤ δ * x * √x)
    calc (801 : ℝ) * (400 * δ * x * √x)
        = 320400 * (δ * x * √x) := by ring
      _ ≤ (313 / 80000 : ℝ) * Real.log ((20001 / 10000 : ℝ) / δ) * √x * (δ * x * √x) := hmul
      _ = (313 / 80000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x * (√x * √x) := by ring
      _ = (313 / 80000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ 2 := by
          rw [hsq_id]; ring
  calc (∫ y in (1 : ℝ)..x, (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y) ^ 2)
      ≤ (801 / 800 : ℝ) * (∫ y in (1 : ℝ)..x, (f y) ^ 2) +
          (801 : ℝ) * (∫ y in (1 : ℝ)..x, (g y) ^ 2) := by rw [← hsplit]; exact hmono
    _ ≤ (801 / 800 : ℝ) * ((51 / 20 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ 2) +
          (801 : ℝ) * (400 * δ * x * √x) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hbp (by norm_num))
          (mul_le_mul_of_nonneg_left hbr (by norm_num))
    _ ≤ (801 / 800 : ℝ) * ((51 / 20 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ 2) +
          (313 / 80000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ 2 := by
        exact add_le_add le_rfl hrem
    _ = (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ 2 := by ring
