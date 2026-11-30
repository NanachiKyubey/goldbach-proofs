import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Finset
namespace GBLinnikWeilDigammaBound

noncomputable def coeff (z : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ)+1)⁻¹ - ((n : ℂ)+z)⁻¹

theorem denom_lb (z : ℂ) {c : ℝ} (hc : c ≤ 1) (hz : c ≤ z.re) (n : ℕ) :
    c*((n:ℝ)+1) ≤ ‖(n:ℂ)+z‖ := by
  calc
    c*((n:ℝ)+1) ≤ (n:ℝ)+z.re := by
      rw [mul_add, mul_one]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)) hz
    _ = ((n:ℂ)+z).re := by simp
    _ ≤ ‖(n:ℂ)+z‖ := Complex.re_le_norm _

theorem coeff_square_bound (z : ℂ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c ≤ 1) (hz : c ≤ z.re) (n : ℕ) :
    ‖coeff z n‖ ≤ (‖z-1‖/c) * (1/((n:ℝ)+1)^2) := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hden := denom_lb z hc hz n
  have hnp : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa [abs_of_pos hn] using Complex.norm_real ((n:ℝ)+1)
  have h1 : (n:ℂ)+1 ≠ 0 := by
    intro hh
    simp [hh] at hnp
    linarith
  have h2 : (n:ℂ)+z ≠ 0 := by
    intro hh
    simp [hh] at hden
    exact (not_lt_of_ge hden) (mul_pos hc₀ hn)
  have heq : coeff z n = (z-1)/(((n:ℂ)+1)*((n:ℂ)+z)) := by
    unfold coeff
    field_simp
    ring
  rw [heq,norm_div,norm_mul,hnp]
  calc
    _ ≤ ‖z-1‖ / (c*((n:ℝ)+1)^2) := by
      apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      calc
        c*((n:ℝ)+1)^2 = ((n:ℝ)+1)*(c*((n:ℝ)+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (le_of_lt hn)
    _ = _ := by simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem coeff_linear_bound (z : ℂ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c ≤ 1) (hz : c ≤ z.re) (n : ℕ) :
    ‖coeff z n‖ ≤ (1+c⁻¹) * (1/((n:ℝ)+1)) := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hnp : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa [abs_of_pos hn] using Complex.norm_real ((n:ℝ)+1)
  calc
    ‖coeff z n‖ ≤ ‖((n:ℂ)+1)⁻¹‖ + ‖((n:ℂ)+z)⁻¹‖ := norm_sub_le _ _
    _ ≤ ((n:ℝ)+1)⁻¹ + (c*((n:ℝ)+1))⁻¹ := by
      rw [norm_inv, norm_inv, hnp]
      exact add_le_add_right (inv_le_inv₀ ((mul_pos hc₀ hn).trans_le
        (denom_lb z hc hz n)) (mul_pos hc₀ hn) |>.2 (denom_lb z hc hz n)) _
    _ = _ := by simp [div_eq_mul_inv, mul_comm, add_mul]

theorem summable_coeff_norm (z : ℂ) (hz : 0 < z.re) : Summable (fun n => ‖coeff z n‖) := by
  let c := min 1 z.re
  have h : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    have H : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
    simpa [Nat.cast_add] using (summable_nat_add_iff 1).2 H
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h.mul_left (‖z-1‖/c))
  exact coeff_square_bound z (lt_min (by norm_num) hz) (min_le_left ..) (min_le_right ..)

theorem tail_pseries_bound (m l : ℕ) (hm : 0 < m) :
    (∑ n ∈ range l, (1/(((m+n:ℕ):ℝ)+1)^2)) ≤
      (m:ℝ)⁻¹ - (((m+l:ℕ):ℝ))⁻¹ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have hb : 0 < ((m+l:ℕ):ℝ) := by exact_mod_cast (show 0 < m+l by omega)
    have hstep : 1/(((m+l:ℕ):ℝ)+1)^2 ≤
        ((m+l:ℕ):ℝ)⁻¹ - (((m+l:ℕ):ℝ)+1)⁻¹ := by
      let x : ℝ := ((m+l:ℕ):ℝ)
      change 1/(x+1)^2 ≤ x⁻¹-(x+1)⁻¹
      have hx : 0 < x := hb
      have hxp : 0 < x+1 := by positivity
      field_simp
      nlinarith
    push_cast at *
    rw [← add_assoc]
    linarith only [ih,hstep]

theorem finite_head_bound (z : ℂ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c ≤ 1) (hz : c ≤ z.re) (m : ℕ) :
    (∑ n ∈ range m, ‖coeff z n‖) ≤ (1+c⁻¹)*(1+Real.log (m:ℝ)) := by
  have hs := sum_le_sum (fun n (_ : n ∈ range m) => coeff_linear_bound z hc₀ hc hz n)
  have hh : (∑ n ∈ range m, 1/((n:ℝ)+1)) = (harmonic m : ℝ) := by
    simp [harmonic, one_div, Rat.cast_sum]
  rw [← mul_sum,hh] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) ?_)
  positivity

/-- For any split index covering the magnitude of z-1, all partial sums
share the same logarithmic-in-index majorant. The tail costs at most 1/c. -/
theorem partial_sum_log_bound (z : ℂ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c ≤ 1) (hz : c ≤ z.re) (m N : ℕ)
    (hm : 0 < m) (hmz : ‖z-1‖ ≤ (m:ℝ)) :
    (∑ n ∈ range N, ‖coeff z n‖) ≤
      (1+c⁻¹)*(1+Real.log (m:ℝ)) + c⁻¹ := by
  by_cases hNm : N ≤ m
  · have h := sum_le_sum_of_subset_of_nonneg (range_mono hNm)
        (fun n _ _ => norm_nonneg (coeff z n))
    exact h.trans ((finite_head_bound z hc₀ hc hz m).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr hc₀.le)))
  · have hh : N = m+(N-m) := by omega
    rw [hh,sum_range_add]
    apply add_le_add (finite_head_bound z hc₀ hc hz m)
    have ht := sum_le_sum (fun n (_ : n ∈ range (N-m)) =>
       coeff_square_bound z hc₀ hc hz (m+n))
    rw [← mul_sum] at ht
    refine ht.trans ?_
    calc
      _ ≤ (‖z-1‖/c)*(m:ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (norm_nonneg _) hc₀.le)
        exact (tail_pseries_bound m (N-m) hm).trans (sub_le_self _ (by positivity))
      _ ≤ ((m:ℝ)/c)*(m:ℝ)⁻¹ := by gcongr
      _ = _ := by field_simp

theorem partial_sum_log_norm_bound (z : ℂ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c ≤ 1) (hz : c ≤ z.re) (N : ℕ) :
    (∑ n ∈ range N, ‖coeff z n‖) ≤
      (1+c⁻¹)*(1+Real.log (‖z-1‖+2)) + c⁻¹ := by
  let m := ⌈‖z-1‖⌉₊+1
  have hm : 0 < m := by dsimp [m]; omega
  have hmz : ‖z-1‖ ≤ (m:ℝ) := by
    dsimp [m]
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))
  have hum : (m:ℝ) ≤ ‖z-1‖+2 := by
    dsimp [m]
    push_cast
    have h := Nat.ceil_lt_add_one (norm_nonneg (z-1))
    linarith
  refine (partial_sum_log_bound z hc₀ hc hz m N hm hmz).trans ?_
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hlog := Real.log_le_log hmR hum
  gcongr

theorem partial_sum_vertical_bound (σ t : ℝ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c ≤ 1) (hσ : c ≤ σ/2) (N : ℕ) :
    (∑ n ∈ range N, ‖coeff ((σ/2:ℝ)+(t/2:ℝ)*Complex.I) n‖) ≤
      (1+c⁻¹)*(1+Real.log (|σ/2-1|+|t|/2+2)) + c⁻¹ := by
  let z : ℂ := (σ/2:ℝ)+(t/2:ℝ)*Complex.I
  have hz : z.re = σ/2 := by simp [z, Complex.mul_re]
  have hN : ‖z-1‖ ≤ |σ/2-1|+|t|/2 := by
    have hA : z-1 = ((σ/2-1:ℝ):ℂ)+(t/2:ℝ)*Complex.I := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
      unfold z
      ring
    rw [hA]
    calc
      _ ≤ ‖((σ/2-1:ℝ):ℂ)‖+‖(t/2:ℝ)*Complex.I‖ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div]; norm_num
  refine (partial_sum_log_norm_bound z hc₀ hc (by rw [hz]; exact hσ) N).trans ?_
  have hlog : Real.log (‖z-1‖+2) ≤ Real.log (|σ/2-1|+|t|/2+2) :=
    Real.log_le_log (by positivity) (by linarith)
  gcongr

#print axioms partial_sum_log_norm_bound
#print axioms partial_sum_vertical_bound
#print axioms partial_sum_log_bound
#print axioms coeff_square_bound
#print axioms coeff_linear_bound
#print axioms summable_coeff_norm
end GBLinnikWeilDigammaBound
