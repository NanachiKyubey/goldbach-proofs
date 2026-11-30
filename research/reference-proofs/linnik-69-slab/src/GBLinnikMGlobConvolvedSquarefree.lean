import GBLinnikMGlobConvolvedBudget

open MeasureTheory Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters
noncomputable section

theorem convolved_global_minor_sqfree {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    {θ Q0 D : ℝ} (hQ0 : 0<Q0) (hD : 16≤D)
    (hMinor : ∀ r : ℚ, Squarefree r.den → (r.den:ℝ) ≤ Q0 → D ≤ |(N:ℝ)*(θ-(r:ℝ))|) :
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
      · by_cases hsf : Squarefree r.den
        · exact (centered_convolution_small hN hD (hMinor r hsf hq)).trans (le_max_right _ _)
        · have hμ := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf
          rw [centered_convolution_identity hN, hμ]
          simp only [Int.cast_zero,zero_div,zero_mul,norm_zero]
          exact (show 0≤7*(N:ℝ)/(2*Q0) by positivity).trans (le_max_left _ _)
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

#print axioms convolved_global_minor_sqfree
end
end GBLinnikMGlobPointwise
