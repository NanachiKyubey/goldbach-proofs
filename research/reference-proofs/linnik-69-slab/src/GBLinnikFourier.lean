import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum

open Finset
namespace GBLinnikFourier

noncomputable def wave (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ))

theorem wave_add (j k : ℤ) (t : ℝ) : wave (j+k) t = wave j t * wave k t := by
  unfold wave
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem wave_orthogonal (k : ℤ) :
    (∫ t in (0:ℝ)..1, wave k t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [wave]
  · have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hc : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) hkc
    unfold wave
    rw [integral_exp_mul_complex hc, if_neg hk]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hExp : Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
      have he : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [he, Complex.exp_int_mul_two_pi_mul_I]
    rw [hExp, sub_self, zero_div]

theorem finite_fourier_coeff {ι : Type*} (s : Finset ι) (a : ι → ℂ) (freq : ι → ℤ) (m : ℤ) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ s, a i * wave (freq i - m) t) =
      ∑ i ∈ s.filter (fun i => freq i = m), a i := by
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul, wave_orthogonal]
    by_cases h : freq i = m <;> simp [h,sub_eq_zero]
  · intro i hi
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop

noncomputable def shiftedPolynomial (d : ℕ) (z : ℂ) : ℂ :=
  z^(12-d)*((z-1/5)/(4/5))^d

theorem shiftedPolynomial_sum (d : ℕ) (hd : d ≤ 12) (z : ℂ) :
    shiftedPolynomial d z = ∑ r ∈ Finset.range (d+1),
      ((d.choose r : ℂ)*(-1/5 : ℂ)^r/(4/5 : ℂ)^d) * z^(12-r) := by
  unfold shiftedPolynomial
  rw [div_pow, sub_eq_add_neg, add_comm z, add_pow, sum_div, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hr' : r ≤ d := by have := mem_range.mp hr; omega
  have he : 12-d+(d-r) = 12-r := by omega
  rw [← he, pow_add]
  simp only [neg_div]
  ring

theorem power_wave_expansion {ι : Type*} [Fintype ι] (n : ℕ)
    (a : ι → ℂ) (f : ι → ℤ) (t : ℝ) :
    (∑ i, a i * wave (f i) t)^n =
      ∑ v : Fin n → ι, (∏ i, a (v i)) * wave (∑ i, f (v i)) t := by
  classical
  have hp : (∑ i, a i * wave (f i) t)^n = ∏ _ : Fin n, (∑ i, a i * wave (f i) t) := by simp
  rw [hp, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold wave
  rw [← Complex.exp_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Int.cast_sum]

end GBLinnikFourier
#print axioms GBLinnikFourier.wave_orthogonal
#print axioms GBLinnikFourier.finite_fourier_coeff
#print axioms GBLinnikFourier.shiftedPolynomial_sum
#print axioms GBLinnikFourier.power_wave_expansion
