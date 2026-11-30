import GBLinnikMGlobShiftDecay

open MeasureTheory Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters
noncomputable section

theorem centered_convolution_small {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {θ D : ℝ} {r : ℚ} (hD : 16≤D) (hd : D≤|(N:ℝ)*(θ-(r:ℝ))|) :
    ‖∫ v, kern v*centeredPole N (shifted N θ v) r‖ ≤
      (N:ℝ)/(2*π*D*(D^2-1)) := by
  let d := (N:ℝ)*(θ-(r:ℝ))
  have hD₀ : 0<D := by linarith
  have hD₁ : 0<D^2-1 := by
    have h := mul_le_mul hD hD (by norm_num : (0:ℝ)≤16) hD₀.le
    nlinarith only [h]
  have hd₀ : 0 < |d| := hD₀.trans_le hd
  have hm : 2*π*D*(D^2-1) ≤ 2*π* |d| *(|d|^2-1) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hd (by positivity)
    · exact sub_le_sub_right (pow_le_pow_left₀ hD₀.le hd 2) _
    · exact hD₁.le
    · positivity
  have hw := (taperOsc_decay (hD.trans hd)).trans
    (one_div_le_one_div_of_le (by positivity) hm)
  have hφ : 1≤(r.den.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr r.pos
  have hμ : |(ArithmeticFunction.moebius r.den:ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=r.den))
  have hμ1 : |(ArithmeticFunction.moebius r.den:ℝ)|/(r.den.totient:ℝ)≤1 := by
    apply (div_le_one (zero_lt_one.trans_le hφ)).mpr
    exact hμ.trans hφ
  rw [centered_convolution_identity hN,norm_mul,norm_mul,norm_div,
    Complex.norm_intCast,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ ((1:ℝ)*(N:ℝ))*(1/(2*π*D*(D^2-1))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hμ1 (Nat.cast_nonneg N)) hw (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Exact overlap-independent global pole convolution on any cutoff-defined
minor region. All constants are in the original amplitude units. -/
theorem convolved_global_minor {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    {θ Q0 D : ℝ} (hQ0 : 0<Q0) (hD : 16≤D)
    (hMinor : ∀ r : ℚ, (r.den:ℝ) ≤ Q0 → D ≤ |(N:ℝ)*(θ-(r:ℝ))|) :
    ‖∫ v, kern v*globalPole N (shifted N θ v)‖ ≤
      max (7*(N:ℝ)/(2*Q0)) ((N:ℝ)/(2*π*D*(D^2-1))) +
      (14*Qglob N/π)*2.081 +
      (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2) := by
  let A : ℝ := max (7*(N:ℝ)/(2*Q0)) ((N:ℝ)/(2*π*D*(D^2-1)))
  let B : ℝ := (14*Qglob N/π)*2.081 +
      (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2)
  change _ ≤ A + (14*Qglob N/π)*2.081 +
       (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2)
  rw [add_assoc]
  change _ ≤ A+B
  by_cases h : ∃ w, |w|≤shiftCut N ∧ ∃ r, IsGlobal N (shifted N θ w) r
  · obtain ⟨w,hw,r,hr⟩ := h
    have he : ‖(∫ v, kern v*globalPole N (shifted N θ v))-
        (∫ v, kern v*centeredPole N (shifted N θ v) r)‖ ≤ B :=
      convolved_near_compare hN hmax hw hr
    have hs : ‖∫ v, kern v*centeredPole N (shifted N θ v) r‖ ≤ A := by
      by_cases hq : (r.den:ℝ) ≤ Q0
      · exact (centered_convolution_small hN hD (hMinor r hq)).trans (le_max_right _ _)
      · exact (centered_convolution_large hN hQ0 (le_of_lt (lt_of_not_ge hq))
          (global_modulus_cap hmax hr.1)).trans (le_max_left _ _)
    have hsum := norm_add_le
      ((∫ v, kern v*globalPole N (shifted N θ v))-(∫ v, kern v*centeredPole N (shifted N θ v) r))
      (∫ v, kern v*centeredPole N (shifted N θ v) r)
    rw [sub_add_cancel] at hsum
    exact hsum.trans ((add_le_add he hs).trans_eq (add_comm _ _))
  · have ht := convolved_no_near hN θ (fun v hv h' => h ⟨v,hv,h'⟩)
    have hA : 0≤A := (show 0≤7*(N:ℝ)/(2*Q0) by positivity).trans (le_max_left _ _)
    have hQ := Qglob_pos hN
    have hY := physical_positive hN
    have hC := GBLinnikLaplaceTail.coeff_pos (6/5)
    unfold B
    exact ht.trans (by
      have hterm : 0 ≤ Yof N*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2) := by positivity
      have hsmall : 0 ≤ (14*Qglob N/π)*2.081 := by positivity
      nlinarith only [hterm,hsmall,hA])

#print axioms centered_convolution_small
#print axioms convolved_global_minor
end
end GBLinnikMGlobPointwise
