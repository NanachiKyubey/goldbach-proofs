import GBLinnikBudget
import Mathlib.Algebra.Ring.GeomSum

open Finset
namespace GBLinnikMajor

theorem cos_shift_sum_eq_zero {N m : ℕ} (hm : 0 < m) (hmN : m < N) (a : ℝ) :
    (∑ n ∈ range N, Real.cos (2*Real.pi*(m:ℝ)*(n:ℝ)/N+a)) = 0 := by
  have hnp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hnC : (N:ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  let z : ℂ := Complex.exp (((2*Real.pi*(m:ℝ)/N : ℝ):ℂ)*Complex.I)
  have hz1 : z ≠ 1 := by
    intro hz
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hz
    have hp : (2 : ℂ)*↑Real.pi*Complex.I ≠ 0 := mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hM : (((m:ℝ)/N : ℝ):ℂ)*(2*↑Real.pi*Complex.I) = (k:ℂ)*(2*↑Real.pi*Complex.I) := by
      convert hk using 1 <;> push_cast <;> ring
    have hq := mul_right_cancel₀ hp hM
    have hkR : (m:ℝ)/N = (k:ℝ) := by exact_mod_cast hq
    have hpR : 0 < (m:ℝ)/N := div_pos (by exact_mod_cast hm) hnp
    have hlt : (m:ℝ)/N < 1 := (div_lt_one hnp).mpr (by exact_mod_cast hmN)
    rw [hkR] at hpR hlt
    have hp' : (0:ℤ) < k := by exact_mod_cast hpR
    have hl' : k < (1:ℤ) := by exact_mod_cast hlt
    omega
  have hzN : z^N = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    have hArg : (N:ℂ)*(((2*Real.pi*(m:ℝ)/N:ℝ):ℂ)*Complex.I) =
        ((m:ℕ):ℂ)*(2*Real.pi*Complex.I) := by
      push_cast
      field_simp
    rw [hArg]
    exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (m:ℤ)
  have hsum := geom_sum_mul z N
  rw [hzN,sub_self,mul_eq_zero] at hsum
  have h := hsum.resolve_right (sub_ne_zero.mpr hz1)
  let u := Complex.exp ((a:ℂ)*Complex.I)
  have h' : (∑ n ∈ range N, u*z^n) = 0 := by rw [← mul_sum,h,mul_zero]
  have hre := congrArg Complex.reCLM h'
  rw [map_sum,map_zero] at hre
  convert hre using 1
  apply sum_congr rfl
  intro n hn
  change _ = (u*z^n).re
  dsimp only [z,u]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  have hArg : (a:ℂ)*Complex.I + (n:ℂ)*(((2*Real.pi*(m:ℝ)/N:ℝ):ℂ)*Complex.I) =
      (((2*Real.pi*(m:ℝ)*(n:ℝ)/N+a : ℝ):ℂ)*Complex.I) := by
    push_cast
    ring
  rw [hArg, Complex.exp_ofReal_mul_I_re]

theorem sine_diff_sq (x a : ℝ) :
    (Real.sin (x+a)^2-Real.sin x^2)^2 =
      Real.sin a^2*((1-Real.cos (4*x+2*a))/2) := by
  have h : Real.sin (x+a)^2-Real.sin x^2 = Real.sin a*Real.sin (2*x+a) := by
    rw [show 2*x+a=x+(x+a) by ring]
    simp only [Real.sin_add, Real.cos_add]
    ring_nf
    linear_combination (Real.sin x^2)*(Real.sin_sq_add_cos_sq a)
  rw [h, mul_pow]
  rw [show 4*x+2*a=2*(2*x+a) by ring, Real.cos_two_mul']
  ring_nf
  linear_combination (Real.sin a^2/2)*(Real.sin_sq_add_cos_sq (x*2+a))

theorem shift_energy {N : ℕ} (hN : 2 < N) :
  ∑ n ∈ range N, (Real.sin (Real.pi*(n+1:ℕ)/N)^2 -
      Real.sin (Real.pi*(n:ℝ)/N)^2)^2 = (N:ℝ)/2*Real.sin (Real.pi/N)^2 := by
  have hpoint (n : ℕ) :
      Real.pi*(n+1:ℕ)/N = Real.pi*(n:ℝ)/N + Real.pi/N := by push_cast; ring
  simp_rw [hpoint, sine_diff_sq]
  rw [← mul_sum, ← sum_div, sum_sub_distrib]
  have h := cos_shift_sum_eq_zero (by decide : (0:ℕ)<2) hN (2*(Real.pi/N))
  simp only [Nat.cast_ofNat] at h
  have hc (n : ℕ) : 4*(Real.pi*(n:ℝ)/N)+2*(Real.pi/N)
      = 2*Real.pi*2*(n:ℝ)/N+2*(Real.pi/N) := by ring
  simp_rw [hc]
  rw [h]
  simp
  ring

end GBLinnikMajor
#print axioms GBLinnikMajor.shift_energy
