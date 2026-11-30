import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
open MeasureTheory intervalIntegral Finset

noncomputable section
namespace GBLinnikDyadicVertical

/-- Use powers of 1/2 rather than subtracting natural exponents. -/
def width (k : ℕ) (d : ℝ) : ℝ := (1/2:ℝ)^k*d

private theorem geom (n : ℕ) :
    (∑ k ∈ range n, (1/2:ℝ)^k) = 2*(1-(1/2:ℝ)^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

theorem geometric_le_two (n : ℕ) : (∑ k ∈ range n, (1/2:ℝ)^k) ≤ 2 := by
  rw [geom]
  have h : 0 ≤ (1/2:ℝ)^n := by positivity
  linarith

theorem squared_growth {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (1+Real.sqrt (a+b))^2≤2*(1+a)+2*b := by
  nlinarith only [sq_nonneg (1-Real.sqrt (a+b)), Real.sq_sqrt (add_nonneg ha hb)]

private theorem integrate_linear (c d w : ℝ) :
    ∫ x in (0:ℝ)..w, c+d*x = c*w+d*w^2/2 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const ((show Continuous (fun x : ℝ => d*x) by fun_prop).intervalIntegrable 0 w),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-- This is exactly the verifier's dyadic multiplicity-times-width accounting.
It counts up to 2^k arcs at modulus 2^k, with both signs of beta. -/
theorem integrated_envelope (n : ℕ) {d a Y : ℝ}
    (hd : 0≤d) (ha : 0≤a) (hY : 0≤Y) :
    (∑ k ∈ range n, (2:ℝ)^k * 2 *
      (∫ x in (0:ℝ)..width k d, (1+Real.sqrt (a+2*Real.pi*Y*x))^2))
      ≤ 4*(1+a)*n*d + 8*Real.pi*Y*d^2 := by
  have hJ (k : ℕ) :
      (∫ x in (0:ℝ)..width k d, (1+Real.sqrt (a+2*Real.pi*Y*x))^2)
      ≤ 2*(1+a)*width k d + (4*Real.pi*Y)*(width k d)^2/2 := by
    rw [← integrate_linear]
    have hw : 0≤width k d := by unfold width; positivity
    apply integral_mono_on hw
      ((show Continuous (fun x : ℝ => (1+Real.sqrt (a+2*Real.pi*Y*x))^2) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => 2*(1+a)+4*Real.pi*Y*x) by fun_prop).intervalIntegrable _ _)
    intro x hx
    have hx₀ : 0≤x := hx.1
    convert squared_growth ha (show 0≤2*Real.pi*Y*x by positivity) using 1; ring
  have hk (k : ℕ) :
      (2:ℝ)^k * 2 * (2*(1+a)*width k d + (4*Real.pi*Y)*(width k d)^2/2) =
      4*(1+a)*d + (4*Real.pi*Y*d^2)*(1/2:ℝ)^k := by
    have hm : (2:ℝ)^k*(1/2:ℝ)^k=1 := by rw [← mul_pow]; norm_num
    unfold width
    linear_combination (4*(1+a)*d+4*Real.pi*Y*d^2*(1/2:ℝ)^k)*hm
  calc
    _ ≤ ∑ k ∈ range n, (2:ℝ)^k * 2 *
        (2*(1+a)*width k d + (4*Real.pi*Y)*(width k d)^2/2) := by
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hJ k) (by positivity)
    _ = (n:ℝ)*(4*(1+a)*d) +
        (4*Real.pi*Y*d^2)*(∑ k ∈ range n, (1/2:ℝ)^k) := by
      simp_rw [hk,sum_add_distrib,← mul_sum]
      simp
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (geometric_le_two n)
        (show 0≤4*Real.pi*Y*d^2 by positivity)
      nlinarith only [h]

/-- Vertical remainder assembly for each of the at most 2^k dyadic
numerators. An unavailable/non-reduced numerator can be assigned zero. -/
theorem sum_arcs (n : ℕ) {d a Y C : ℝ}
    (hd : 0≤d) (ha : 0≤a) (hY : 0≤Y) (hC : 0≤C)
    (E : (k : ℕ) → Fin (2^k) → ℝ → ℝ)
    (hi : ∀ k j, IntervalIntegrable (E k j) volume (-width k d) (width k d))
    (hE : ∀ k j x, |x|≤width k d →
      E k j x ≤ C*(1+Real.sqrt (a+2*Real.pi*Y*|x|))^2) :
    (∑ k ∈ range n, ∑ j : Fin (2^k),
      ∫ x in -width k d..width k d, E k j x)
      ≤ C*(4*(1+a)*n*d+8*Real.pi*Y*d^2) := by
  let F (x : ℝ) := (1+Real.sqrt (a+2*Real.pi*Y*x))^2
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hAbs (w : ℝ) (hw : 0≤w) :
      ∫ x in -w..w, C*F |x| = C*(2*(∫ x in (0:ℝ)..w, F x)) := by
    have hc : Continuous (fun x => C*F |x|) := continuous_const.mul (hF.comp continuous_abs)
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-w) 0) (hc.intervalIntegrable 0 w)]
    have hp : (∫ x in (0:ℝ)..w, C*F |x|) = C*(∫ x in (0:ℝ)..w, F x) := by
      rw [← intervalIntegral.integral_const_mul]
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le hw] at hx
      change C * F |x| = C * F x
      rw [abs_of_nonneg hx.1]
    have hn : (∫ x in -w..(0:ℝ), C*F |x|) = ∫ x in (0:ℝ)..w, C*F |x| := by
      have he := integral_comp_neg (f := fun x : ℝ => C*F |x|) (a := (0:ℝ)) (b := w)
      simp only [neg_zero] at he
      rw [← he]
      apply integral_congr
      intro x _
      change C * F |(-x)| = C * F |x|
      rw [abs_neg]
    rw [hn,hp]
    ring
  have hk' (k : ℕ) (j : Fin (2^k)) :
      (∫ x in -width k d..width k d, E k j x) ≤
      C*(2*(∫ x in (0:ℝ)..width k d, F x)) := by
    have hw : 0≤width k d := by unfold width; positivity
    rw [← hAbs _ hw]
    apply integral_mono_on (by linarith) (hi k j)
      ((continuous_const.mul (hF.comp continuous_abs)).intervalIntegrable _ _)
    intro x hx
    exact hE k j x (abs_le.mpr hx)
  calc
    _ ≤ ∑ k ∈ range n, ∑ _ : Fin (2^k), C*(2*(∫ x in (0:ℝ)..width k d, F x)) :=
      sum_le_sum fun k _ => sum_le_sum fun j _ => hk' k j
    _ = C*(∑ k ∈ range n, (2:ℝ)^k*2*(∫ x in (0:ℝ)..width k d, F x)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      simp [nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (integrated_envelope n hd ha hY) hC

#print axioms geometric_le_two
#print axioms integrated_envelope
#print axioms sum_arcs
end GBLinnikDyadicVertical
