import GBLinnikMGlobShiftMeasure
import GBLinnikCompactFullL1

open MeasureTheory Set Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
noncomputable section

theorem shiftCut_eq {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    shiftCut N=√(N:ℝ)/10000 := by
  have hn := N_pos_real hN
  have hq : ((N:ℝ)^(1/4:ℝ))^2=√(N:ℝ) := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hn.le, Real.sqrt_eq_rpow]
    norm_num
  unfold shiftCut Qglob
  rw [mul_pow,hq]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hn)]
  nlinarith only [Real.sq_sqrt hn.le]

lemma shiftCut_ge {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    16 ≤ shiftCut N := by
  rw [shiftCut_eq hN]
  apply (le_div_iff₀ (by norm_num)).2
  apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)).2
  have hN' : (18888854245460153466880:ℕ) < N := by simpa using hN
  have hR : (18888854245460153466880:ℝ) ≤ N := by exact_mod_cast hN'.le
  exact (show (16*10000:ℝ)^2≤18888854245460153466880 by norm_num).trans hR

lemma tail_mass_at_shift {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    (∫ v in {v : ℝ | shiftCut N < |v|}, ‖kern v‖) ≤
      GBLinnikLaplaceTail.coeff (6/5) / (shiftCut N)^2 := by
  have hpos : 0 ≤ shiftCut N := (by norm_num : (0:ℝ)≤16).trans (shiftCut_ge hN)
  have h := GBLinnikLaplaceTail.tail_upper (6/5) (shiftCut N) 0 (shiftCut_ge hN) (by norm_num)
  simp only [Real.rpow_zero, one_mul, zero_sub, sub_zero, Real.rpow_neg hpos, Real.rpow_two] at h
  refine h.trans_eq ?_
  unfold GBLinnikLaplaceTail.coeff
  ring

/-- Norm-integral comparison with separate near and far constants. -/
private theorem integrate_compare {V A B : ℝ} (hA : 0≤A) (hB : 0≤B) {F P : ℝ → ℂ}
    (hF : Integrable (fun v => kern v*F v)) (hP : Integrable (fun v => kern v*P v))
    (hNear : ∀ v, |v|≤V → ‖F v-P v‖≤A) (hFar : ∀ v, V < |v| → ‖F v-P v‖≤B) :
    ‖(∫ v, kern v*F v)-(∫ v, kern v*P v)‖ ≤
      A*2.081+B*(∫ v in {v : ℝ | V < |v|}, ‖kern v‖) := by
  let T : Set ℝ := {v | V < |v|}
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  have hk := GBLinnikLaplaceTail.kernel_integrable (6/5) (by norm_num)
  have he : (fun v => kern v*(F v-P v)) =
      ((fun v => kern v*F v)-(fun v => kern v*P v)) := by
    funext v
    exact mul_sub _ _ _
  have hδ : Integrable (fun v => kern v*(F v-P v)) := he.symm ▸ (hF.sub hP)
  have hA' := hk.norm.const_mul A
  have hB' := (hk.norm.const_mul B).indicator hT
  have hm (v : ℝ) : ‖kern v*(F v-P v)‖ ≤
      A*‖kern v‖+T.indicator (fun v => B*‖kern v‖) v := by
    rw [norm_mul, mul_comm ‖kern v‖,Set.indicator_apply]
    split_ifs with hv
    · exact (mul_le_mul_of_nonneg_right (hFar v hv) (norm_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg hA (norm_nonneg _)))
    · exact (mul_le_mul_of_nonneg_right (hNear v (le_of_not_gt hv)) (norm_nonneg _)).trans_eq (by ring)
  rw [←integral_sub hF hP]
  simp_rw [←mul_sub]
  apply (norm_integral_le_integral_norm _).trans
  have hi := integral_mono hδ.norm (hA'.add hB') hm
  change (∫ v, ‖kern v*(F v-P v)‖) ≤ ∫ v, A*‖kern v‖+T.indicator (fun v => B*‖kern v‖) v at hi
  rw [integral_add hA' hB', integral_indicator hT, integral_const_mul,integral_const_mul] at hi
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left GBLinnikCompactL1.kernel_l1_numeric hA)
    (le_refl _))

/-- Actual centered pole convolution comparison. If a near global core is
present, fix that center over all v and pay only the off-core plus tail error. -/
theorem convolved_near_compare {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    {θ w : ℝ} {r : ℚ} (hw : |w|≤shiftCut N) (hr : IsGlobal N (shifted N θ w) r) :
    ‖(∫ v, kern v*globalPole N (shifted N θ v))-
      (∫ v, kern v*centeredPole N (shifted N θ v) r)‖ ≤
      (14*Qglob N/π)*2.081 +
        (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2) := by
  have hQ := Qglob_pos hN
  have hY := physical_positive hN
  refine (integrate_compare (by positivity) (by positivity)
    (global_shift_integrable hN θ) (centered_shift_integrable hN θ r)
    (fun _ hv => near_comparison hN hmax hv hw hr) (fun v _ => far_comparison hN θ v r)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_mass_at_shift hN) (show 0≤2*Yof N by linarith))

/-- If no shifted core is encountered in the near window, the entire
global-pole convolution costs just one tail instead of two. -/
theorem convolved_no_near {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (θ : ℝ)
    (hn : ∀ v, |v|≤shiftCut N → ¬∃ r, IsGlobal N (shifted N θ v) r) :
    ‖∫ v, kern v*globalPole N (shifted N θ v)‖ ≤
      (Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2) := by
  have hY := physical_positive hN
  have hC := integrate_compare (V:=shiftCut N) (A:=0) (B:=Yof N)
    (by norm_num) hY.le (global_shift_integrable hN θ) (P:=fun _ => 0)
    (by simp) (fun v hv => by simp [globalPole_zero (hn v hv)])
    (fun v _ => by simpa using global_abs_le_Y hN (shifted N θ v))
  simp only [mul_zero, integral_zero,sub_zero,zero_mul,zero_add] at hC
  exact hC.trans (mul_le_mul_of_nonneg_left (tail_mass_at_shift hN) hY.le)

#print axioms convolved_near_compare
#print axioms convolved_no_near
end
end GBLinnikMGlobPointwise
