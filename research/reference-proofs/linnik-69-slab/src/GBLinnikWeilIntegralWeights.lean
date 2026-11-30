import GBLinnikWeilNumericalPoint

open Set MeasureTheory
namespace GBLinnikWeilIntegralWeights
open GBLinnikWeilJointShape GBLinnikWeilLogWeight GBLinnikWeilCentralGrid
open GBLinnikWeilIntegralGrid GBLinnikWeilIntegralParameters
open GBLinnikWeilNumericalPoint

theorem log_upper_fast {x h : ℚ} (hx : 0 < x) (hm : |h| ≤ 32)
    (hh : x ≤ (GBLinnikWeilFastExp.bounds h).1) : Real.log (x:ℝ) ≤ (h:ℝ) := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  apply Real.exp_le_exp.mp
  rw [Real.exp_log hx']
  exact ((Rat.cast_le (K:=ℝ)).mpr hh).trans (GBLinnikWeilFastExp.bounds_spec hm).1

theorem weight_upper {b c L t j R : ℝ} (hL : 0 < L)
    (hj : Real.log (t^2+c) ≤ j) (hR : (1/2:ℝ)+max 0 (b+j/2)/L ≤ R) :
    weight b c L t ≤ R := by
  unfold weight
  exact le_trans (by gcongr) hR

theorem tail_upper {U T b c L d gh rh R : ℝ}
    (hU : 0 ≤ U) (hL : 0 < L) (hT : 0 < T) (hd : 0 < d)
    (hd' : d ≤ Real.pi/2-Real.arctan U)
    (hg : maxJoint U T ≤ gh) (hr : weight b c L T ≤ rh)
    (hR : gh*(rh/d+1/(T*L*d^2)) ≤ R) :
    let δ := Real.pi/2-Real.arctan U
    maxJoint U T*(weight b c L T/δ+1/(T*L*δ^2)) ≤ R := by
  dsimp only
  let δ := Real.pi/2-Real.arctan U
  have hδ : 0 < δ := hd.trans_le hd'
  have hw : 0 ≤ weight b c L T := weight_nonneg _ _ _ hL
  have hg0 : 0 ≤ maxJoint U T := by
    simpa [G,abs_of_pos hT] using G_nonneg hU T
  have h1 : weight b c L T/δ ≤ rh/d :=
    (div_le_div_of_nonneg_left hw hd hd').trans (div_le_div_of_nonneg_right hr hd.le)
  have h2 : 1/(T*L*δ^2) ≤ 1/(T*L*d^2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 2) (by positivity)
  exact (mul_le_mul hg (add_le_add h1 h2) (by positivity) (hg0.trans hg)).trans hR

/-- A single uniform enclosure integrates over every actual parameter under
the right/left rational endpoints of the given denominator row. -/
theorem row_integral {U U' b b' c c' L L' : ℝ}
    (hU : 1 ≤ U) (hUU : U ≤ U') (hb : b ≤ b') (hc : 0 < c) (hcc : c ≤ c')
    (hL : 0 < L') (hLL : L' ≤ L)
    {n : ℕ} (t gh rh : ℕ → ℝ) (hz : t 0 = 0) (ht : Monotone t)
    (hg : ∀ j < n, maxJoint U' (t j) ≤ gh j)
    (hr : ∀ j < n, weight b' c' L' (t (j+1)) ≤ rh j)
    (hT : t n = max 40 (16*U'))
    {d H R C P : ℝ} (hd : 0 < d) (hd' : d ≤ Real.pi/2-Real.arctan U')
    (hH : maxJoint U' (t n) ≤ H) (hR : weight b' c' L' (t n) ≤ R)
    (hC : H*(R/d+1/(t n*L'*d^2)) ≤ C)
    (hP : ((∑ j ∈ Finset.range n, gh j * rh j * (t (j+1) - t j)) + C)
      ≤ P*Real.pi) :
    (∫ s in Ioi (0:ℝ), G U s * weight b c L s)/Real.pi ≤ P := by
  have hCond := cutoff_conditions U' (hU.trans hUU)
  rw [← hT] at hCond
  have hU' : 0 ≤ U' := by linarith
  have hmono := half_integral_mono_params hU hUU hb hc hcc hL hLL
  refine hmono.trans ((integral_bound (b:=b') (c:=c') (L:=L') hU' (hc.trans_le hcc)
     hL t gh rh hz ht hg hr hCond.1 hCond.2.1 hCond.2.2).trans ?_)
  apply (div_le_iff₀ Real.pi_pos).2
  exact (add_le_add le_rfl (tail_upper hU' hL (by linarith [hCond.1]) hd hd' hH hR hC)).trans hP

#print axioms row_integral
#print axioms log_upper_fast
end GBLinnikWeilIntegralWeights
