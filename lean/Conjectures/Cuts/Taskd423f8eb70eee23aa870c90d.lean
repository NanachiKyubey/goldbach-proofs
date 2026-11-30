import Mathlib

namespace GaussianAdditiveCoefficient

open Finset MeasureTheory

private noncomputable def mode (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))

private theorem integral_mode (m : ℤ) :
    (∫ t : ℝ in 0..1, mode m t) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [mode]
  · have hc : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    unfold mode
    rw [integral_exp_mul_complex hc]
    simp [hm, Complex.exp_int_mul_two_pi_mul_I]

/-- The `n`th additive Fourier coefficient of the square is the additive convolution at `n`. -/
theorem additive_coefficient (w : ℕ → ℝ) (n : ℕ) :
    (∫ t : ℝ in 0..1,
      (∑ j ∈ Finset.range (n+1), (w j : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (t : ℂ)))^2 *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))).re =
      ∑ j ∈ Finset.range (n+1), w j * w (n-j) := by
  let term (j k : ℕ) (t : ℝ) :=
    ((w j : ℂ) * (w k : ℂ)) * mode ((j : ℤ) + k - n) t
  have expand (t : ℝ) :
      (∑ j ∈ range (n+1), (w j : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * j * t))^2 *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * n * t)) =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), term j k t := by
    rw [sq, sum_mul, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro k _
    unfold term mode
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    rw [show (w j : ℂ) * Complex.exp _ * ((w k : ℂ) * Complex.exp _) * Complex.exp _ =
        ((w j : ℂ) * (w k : ℂ)) *
        ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I * j * t) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k * t)) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * n * t))) by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  have cont (j k : ℕ) : Continuous (term j k) := by unfold term mode; fun_prop
  have row (j : ℕ) (hj : j ∈ range (n+1)) :
      (∑ k ∈ range (n+1), ∫ t : ℝ in 0..1, term j k t) = (w j : ℂ) * (w (n-j) : ℂ) := by
    have hjle := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have eval (k : ℕ) : (∫ t : ℝ in 0..1, term j k t) =
        if k = n-j then (w j : ℂ) * (w k : ℂ) else 0 := by
      have hfreq : (j : ℤ) + k - n = 0 ↔ k = n-j := by omega
      unfold term
      rw [intervalIntegral.integral_const_mul, integral_mode]
      rw [if_congr hfreq rfl rfl]
      split_ifs <;> simp
    simp_rw [eval]
    simp [Nat.lt_succ_of_le (Nat.sub_le n j)]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (continuous_finsetSum _ (fun k _ => cont j k)).intervalIntegrable 0 1)]
  have inner (j : ℕ) (hj : j ∈ range (n+1)) :
      (∫ t : ℝ in 0..1, ∑ k ∈ range (n+1), term j k t) = (w j : ℂ) * (w (n-j) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => (cont j k).intervalIntegrable 0 1)]
    exact row j hj
  rw [sum_congr rfl inner, Complex.re_sum]
  simp

end GaussianAdditiveCoefficient

theorem Conjectures.Cuts.Taskd423f8eb70eee23aa870c90d : (∀ (x1 : ℕ → ℝ) (x2 : ℕ), (fun (x3 : ℕ → ℝ) (x4 : ℕ) => (∫ (x5 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x6 ∈ Finset.range (x4 + (1 : ℕ)), ↑(x3 x6) * Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x6 * ↑x5)) ^ (2 : ℕ) * Complex.exp (-((2 : ℂ) * ↑Real.pi * Complex.I * ↑x4 * ↑x5))).re) x1 x2 = ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), x1 x3 * x1 (x2 - x3)) := GaussianAdditiveCoefficient.additive_coefficient
