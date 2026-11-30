import GBLinnikDigammaUpper
import GBLinnikWeilDigammaEuler
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter Finset Set
open scoped Topology
namespace GBLinnikWeilDigammaSharp
open GBLinnikDigammaUpper
noncomputable section

theorem log_le_symm {r : ℝ} (hr : 1 ≤ r) :
    Real.log r ≤ (r-r⁻¹)/2 := by
  let f : ℝ → ℝ := fun x => (x-x⁻¹)/2-Real.log x
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((x-1)^2/(2*x^2)) x := by
    have h := (((hasDerivAt_id x).sub ((hasDerivAt_id x).inv hx.ne')).div_const 2).sub
      (Real.hasDerivAt_log hx.ne')
    convert h using 1
    · rfl
    · simp only [id]
      field_simp
      ring
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd x (by linarith [hx.out])).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (lt_of_lt_of_le zero_lt_one
        (Set.mem_Ici.mp (interior_subset hx)))).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x (by have hh : (1:ℝ) < x := hx; linarith)).deriv]
    positivity
  have h := hm (show (1:ℝ) ∈ Set.Ici 1 from Set.mem_Ici.mpr le_rfl) (show r ∈ Set.Ici 1 from hr) hr
  simpa [f,sub_nonneg] using h

def B (x y : ℝ) (n : ℕ) : ℝ := (1/4-(x+n)/2)/((x+n)^2+y^2)

theorem increment_sharp {x y : ℝ} (hx : 1/2 ≤ x) (n : ℕ) :
    F x y (n+1)-F x y n ≤ A x y n + B x y n - B x y (n+1) := by
  let u := x+(n:ℝ)
  let D := u^2+y^2
  let E := (u+1)^2+y^2
  have hu : 0 < u := by dsimp [u]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hDE : D ≤ E := by dsimp [D,E]; nlinarith
  have h := log_le_symm ((one_le_div hD).mpr hDE)
  rw [Real.log_div hE.ne' hD.ne',inv_div] at h
  unfold F A B
  push_cast
  rw [← add_assoc x (n:ℝ) 1]
  change Real.log E/2-Real.log D/2 ≤ u/D+(1/4-u/2)/D-(1/4-(u+1)/2)/E
  have he : (E/D-D/E)/4 = u/D+(1/4-u/2)/D-(1/4-(u+1)/2)/E := by
    field_simp
    dsimp [D,E]
    ring
  linarith only [h,he]

private theorem telB (x y : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (A x y j+B x y j-B x y (j+1))) =
    (∑ j ∈ range n, A x y j)+B x y 0-B x y n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,ih]; ring

theorem euler_approximant_sharp {x y : ℝ} (hx : 1/2 ≤ x) (n : ℕ) (hn : n ≠ 0) :
    Real.log (n:ℝ) - ∑ j ∈ range (n+1), A x y j ≤ F x y 0 := by
  have h := sum_le_sum (s := range n) (fun j _ => increment_sharp (y:=y) hx j)
  rw [telescoping_increments,telB] at h
  have hB₀ : B x y 0 ≤ 0 := by
    unfold B
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    push_cast
    linarith
  have hBₙ : 0 ≤ B x y n + A x y n := by
    unfold B A
    rw [← add_div]
    apply div_nonneg _ (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hF : Real.log (n:ℝ) ≤ F x y n := by
    have hp := pow_le_pow_left₀ hn₀.le (show (n:ℝ) ≤ x+n by linarith) 2
    have hl := Real.log_le_log (sq_pos_of_pos hn₀)
      (show (n:ℝ)^2 ≤ (x+n)^2+y^2 by nlinarith only [hp,sq_nonneg y])
    rw [Real.log_pow] at hl
    unfold F
    norm_num at hl
    linarith
  rw [sum_range_succ]
  linarith only [h,hB₀,hBₙ,hF]

/-- Exact logarithmic upper bound for the real part of digamma on Re z≥1/2. -/
theorem digamma_re_le {z : ℂ} (hx : 1/2 ≤ z.re) :
    (Complex.digamma z).re ≤ Real.log (z.re^2+z.im^2)/2 := by
  have hEuler := GBLinnikWeilDigammaEuler.tendsto_euler_digamma (z := z)
    (show 0 < z.re by linarith)
  have hL := Complex.continuous_re.continuousAt.tendsto.comp hEuler
  apply le_of_tendsto hL
  filter_upwards [eventually_ne_atTop 0] with n hn
  change (Complex.log (n:ℂ)-∑ j ∈ range (n+1), (z+(j:ℂ))⁻¹).re ≤ _
  rw [Complex.sub_re,Complex.log_re,Complex.norm_natCast,Complex.re_sum]
  have he (j : ℕ) : ((z+(j:ℂ))⁻¹).re = A z.re z.im j := by
    rw [Complex.inv_re,Complex.normSq_apply]
    simp [A,pow_two]
  simp_rw [he]
  simpa [F] using euler_approximant_sharp (y:=z.im) hx n hn

#print axioms log_le_symm
#print axioms digamma_re_le
end
end GBLinnikWeilDigammaSharp
