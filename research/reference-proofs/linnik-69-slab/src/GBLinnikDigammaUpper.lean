import GBLinnikWeilRightDecomp

import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

open Finset
open scoped Topology
namespace GBLinnikDigammaUpper

noncomputable def F (x y : ℝ) (n : ℕ) : ℝ :=
  Real.log ((x+n)^2+y^2) / 2

noncomputable def A (x y : ℝ) (n : ℕ) : ℝ :=
  (x+n)/((x+n)^2+y^2)

theorem increment_le {x y : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    F x y (n+1)-F x y n ≤ A x y n + (1/2:ℝ)/(n+1)^2 := by
  let u := x+(n:ℝ)
  let D := u^2+y^2
  have hu : 0 < u := by dsimp [u]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hD' : 0 < (u+1)^2+y^2 := by positivity
  have hr := Real.log_le_sub_one_of_pos (div_pos hD' hD)
  rw [Real.log_div hD'.ne' hD.ne'] at hr
  have hratio : ((u+1)^2+y^2)/D-1 = 2*(u/D)+(1/2:ℝ)/D*2 := by
    field_simp; dsimp [D]; ring
  rw [hratio] at hr
  have hden : ((n:ℝ)+1)^2 ≤ D := by
    have h := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity) (show (n:ℝ)+1 ≤ u by dsimp [u]; linarith) 2
    dsimp [D]
    linarith only [h,sq_nonneg y]
  have hfrac := div_le_div_of_nonneg_left (show 0≤(1/2:ℝ) by norm_num)
    (show 0<((n:ℝ)+1)^2 by positivity) hden
  unfold F A
  push_cast
  rw [← add_assoc x (n:ℝ) 1]
  change Real.log ((u+1)^2+y^2)/2 - Real.log D/2 ≤ u/D + _
  linarith only [hr,hfrac]

/-- Elementary reciprocal-square bound, taking the first term separately. -/
theorem reciprocal_square_sum_succ (n : ℕ) :
    ∑ j ∈ range (n+1), (1:ℝ)/((j:ℝ)+1)^2 ≤ 2 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have hx : 0 < (n:ℝ)+1 := by positivity
    have hy : 0 < (n:ℝ)+2 := by positivity
    have hprod : ((n:ℝ)+1)*((n:ℝ)+2) ≤ ((n:ℝ)+2)^2 := by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
    have hdiv := one_div_le_one_div_of_le (mul_pos hx hy) hprod
    have htel : 1/(((n:ℝ)+1)*((n:ℝ)+2)) = 1/((n:ℝ)+1)-1/((n:ℝ)+2) := by
      field_simp [hx.ne',hy.ne'] <;> ring
    rw [htel] at hdiv
    have ha : (n:ℝ)+1+1 = (n:ℝ)+2 := by ring
    rw [ha]
    linarith only [ih,hdiv]

theorem telescoping_increments (x y : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (F x y (i+1)-F x y i) = F x y n-F x y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    ring

theorem euler_approximant_le {x y : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : n ≠ 0) :
    Real.log (n:ℝ) - ∑ j ∈ range (n+1), A x y j ≤ F x y 0+1 := by
  have hs := sum_le_sum (s := range (n+1)) (fun i _ => increment_le (y:=y) hx i)
  rw [telescoping_increments,sum_add_distrib] at hs
  simp_rw [div_eq_mul_inv] at hs
  rw [← mul_sum] at hs
  have hu := reciprocal_square_sum_succ n
  simp_rw [one_div] at hu
  have hInv : 0 ≤ ((n:ℝ)+1)⁻¹ := by positivity
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero hn
  have hN : (n:ℝ)^2 ≤ (x+((n+1:ℕ):ℝ))^2+y^2 := by
    have ht : (n:ℝ) ≤ x+((n+1:ℕ):ℝ) := by push_cast; linarith
    have hsq := pow_le_pow_left₀ hp.le ht 2
    linarith only [hsq,sq_nonneg y]
  have hl := Real.log_le_log (sq_pos_of_pos hp) hN
  rw [Real.log_pow] at hl
  unfold F at *
  norm_num at hs hl ⊢
  linarith only [hs,hu,hInv,hl]

open Filter in
theorem digamma_re_le_from_euler {z : ℂ} (hx : 1 ≤ z.re)
    (hEuler : Tendsto (fun n : ℕ => Complex.log (n:ℂ) -
        ∑ j ∈ range (n+1), (z+(j:ℂ))⁻¹) atTop (𝓝 (Complex.digamma z))) :
    (Complex.digamma z).re ≤ (Real.log (z.re^2+z.im^2))/2+1 := by
  have hL := Complex.continuous_re.continuousAt.tendsto.comp hEuler
  apply le_of_tendsto hL
  filter_upwards [eventually_ne_atTop 0] with n hn
  change (Complex.log (n:ℂ)-∑ j ∈ range (n+1), (z+(j:ℂ))⁻¹).re ≤ _
  rw [Complex.sub_re,Complex.log_re,Complex.norm_natCast,Complex.re_sum]
  have he (j : ℕ) : ((z+(j:ℂ))⁻¹).re = A z.re z.im j := by
    rw [Complex.inv_re,Complex.normSq_apply]
    simp [A,pow_two]
  simp_rw [he]
  simpa [F] using euler_approximant_le (y:=z.im) hx n hn

#print axioms digamma_re_le_from_euler
end GBLinnikDigammaUpper
