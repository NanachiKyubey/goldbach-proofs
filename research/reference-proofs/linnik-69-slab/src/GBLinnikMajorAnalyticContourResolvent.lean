import GBLinnikMajorAnalyticContourXiArch
import GBLinnikMajorAnalyticContourZeroFamily

open Complex Set MeasureTheory Finset
namespace GBLinnikMajorAnalyticContourResolvent
open GBLinnikMajorAnalyticGlobalRow
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticHadamardBridge GBLinnikMajorAnalyticContourZeroFamily
noncomputable section

lemma point_separation (σ t : ℝ) (r : ℂ) (hr : r.re=1/2) :
    ‖point σ t-r‖^2 = (σ-1/2)^2+(t-r.im)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hp : (point σ t).re=σ := by simp [point,Complex.mul_re]
  have hi : (point σ t).im=t := by simp [point,Complex.mul_im]
  rw [sub_re,sub_im,hp,hi,hr]
  ring

/-- The exact left/right resolvent coefficient 9/2 at σ=1/4 versus 5/2.
Both evaluations have the same imaginary part. -/
theorem term_bound (t : ℝ) (r : ℂ) (hr : r.re=1/2) :
    ‖term r (point (1/4) t)-term r (point (5/2) t)‖ ≤
      (9/2:ℝ)*(4/(4+(t-r.im)^2)) := by
  let A := point (1/4) t-r
  let B := point (5/2) t-r
  have hA : ‖A‖^2=1/16+(t-r.im)^2 := by
    have h := point_separation (1/4) t r hr
    convert h using 1 <;> ring
  have hB : ‖B‖^2=4+(t-r.im)^2 := by
    have h := point_separation (5/2) t r hr
    convert h using 1 <;> ring
  have hAp : 0<‖A‖ := by
    have h : 0<‖A‖^2 := by rw [hA]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp h))
  have hBp : 0<‖B‖ := by
    have h : 0<‖B‖^2 := by rw [hB]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp h))
  have hA0 := norm_pos_iff.mp hAp
  have hB0 := norm_pos_iff.mp hBp
  have hE : B-A=(9/4:ℂ) := by unfold A B point; push_cast; ring
  have hTerm : term r (point (1/4) t)-term r (point (5/2) t) = (9/4:ℂ)/(A*B) := by
    unfold term
    change (A⁻¹+r⁻¹)-(B⁻¹+r⁻¹)=_
    rw [show (A⁻¹+r⁻¹)-(B⁻¹+r⁻¹)=A⁻¹-B⁻¹ by ring,← hE]
    field_simp
  have hNorm : ‖B‖≤8*‖A‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,hA,hB]
    nlinarith [sq_nonneg (t-r.im)]
  rw [hTerm,norm_div,norm_mul,norm_div,norm_ofNat,norm_ofNat,← hB]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_right hNorm (norm_nonneg B)
  nlinarith only [h]

/-- The genus-one exponential term cancels in the same-height comparison,
leaving exactly the scaled Lorentzian row. -/
theorem canonical_difference {ι : Type*} (F : ℂ → ℂ) (ρ : ι → ℂ) (m : ι → ℕ)
    (hc : canonicalLogDeriv F ρ m) (hρ : ∀ i, (ρ i).re=1/2) (t : ℝ)
    (hL : F (point (1/4) t) ≠ 0) (hR : F (point (5/2) t) ≠ 0)
    (hSum : Summable (fun i => (m i:ℝ)*(4/(4+(t-(ρ i).im)^2)))) :
    ‖logDeriv F (point (1/4) t)-logDeriv F (point (5/2) t)‖ ≤
      (9/2:ℝ)*(∑' i, (m i:ℝ)*(4/(4+(t-(ρ i).im)^2))) := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨sL,eL⟩ := hc _ hL
  obtain ⟨sR,eR⟩ := hc _ hR
  let b (i : ι) := (m i:ℂ)*(term (ρ i) (point (1/4) t)-term (ρ i) (point (5/2) t))
  have hb (i : ι) : ‖b i‖ ≤ (9/2:ℝ)*((m i:ℝ)*(4/(4+(t-(ρ i).im)^2))) := by
    unfold b
    rw [norm_mul,Complex.norm_natCast]
    convert mul_le_mul_of_nonneg_left (term_bound t (ρ i) (hρ i)) (Nat.cast_nonneg (α:=ℝ) (m i))
      using 1 <;> ring
  have hs : Summable (fun i => ‖b i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hSum.mul_left _)
  have he : logDeriv F (point (1/4) t)-logDeriv F (point (5/2) t) = ∑' i, b i := by
    rw [eL,eR]
    rw [show (c+(∑' i, (m i:ℂ)*term (ρ i) (point (1/4) t)))-
        (c+(∑' i, (m i:ℂ)*term (ρ i) (point (5/2) t))) =
        (∑' i, (m i:ℂ)*term (ρ i) (point (1/4) t))-
        (∑' i, (m i:ℂ)*term (ρ i) (point (5/2) t)) by abel,
      ← sL.tsum_sub sR]
    simp only [b,mul_sub]
  rw [he]
  apply (norm_tsum_le_tsum_norm hs).trans
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hb (hSum.mul_left _)

end
end GBLinnikMajorAnalyticContourResolvent
#print axioms GBLinnikMajorAnalyticContourResolvent.canonical_difference
