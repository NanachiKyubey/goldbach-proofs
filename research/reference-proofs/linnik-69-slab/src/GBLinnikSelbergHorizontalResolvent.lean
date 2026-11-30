import GBLinnikMajorAnalyticContourResolvent
import GBLinnikSelbergLogGoodHeight

open Complex Set MeasureTheory Finset
noncomputable section
namespace GBLinnikSelbergHorizontalResolvent
set_option maxHeartbeats 800000
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticContourResolvent
open GBLinnikMajorAnalyticHadamardBridge

theorem term_bound (σ t d : ℝ) (hσ : σ∈Icc (1/4:ℝ) 2) (hd : 0<d) (hd1 : d≤1)
    (r : ℂ) (hr : r.re=1/2) (hg : d≤|t-r.im|) :
    ‖term r (point σ t)-term r (point (5/2) t)‖ ≤
      (3/d:ℝ)*(4/(4+(t-r.im)^2)) := by
  let A := point σ t-r
  let B := point (5/2) t-r
  have hA0 : d≤‖A‖ := by
    have hh := abs_im_le_norm A
    change |(point σ t-r).im| ≤ _ at hh
    rw [sub_im, show (point σ t).im=t by simp [point,mul_im]] at hh
    exact hg.trans hh
  have hAp : 0<‖A‖ := hd.trans_le hA0
  have hB : ‖B‖^2=4+(t-r.im)^2 := by
    have h := point_separation (5/2) t r hr
    convert h using 1 <;> ring
  have hBp : 0<‖B‖ := by
    have h : 0<‖B‖^2 := by rw [hB]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp h))
  have hAne := norm_pos_iff.mp hAp
  have hBne := norm_pos_iff.mp hBp
  have hE : B-A=(5/2:ℂ)-(σ:ℂ) := by unfold A B point; push_cast; ring
  have hDiff : ‖B-A‖ ≤ 3 := by
    rw [hE,show (5/2:ℂ) = ((5/2:ℝ):ℂ) by norm_num,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hσ.2])]
    linarith [hσ.1]
  have hBbound : d*‖B‖ ≤ 4*‖A‖ := by
    have h0 := (show ‖B‖ ≤ ‖A‖+‖B-A‖ by
      calc
        _ = ‖A+(B-A)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _).trans (add_le_add_right hDiff _)
    calc
      _ ≤ d*(‖A‖+3) := mul_le_mul_of_nonneg_left h0 hd.le
      _ ≤ 1*‖A‖+3*‖A‖ := by
        rw [mul_add,mul_comm d (3:ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hA0 (by norm_num))
      _ = _ := by ring
  have hTerm : term r (point σ t)-term r (point (5/2) t) = (B-A)/(A*B) := by
    unfold term
    change (A⁻¹+r⁻¹)-(B⁻¹+r⁻¹)=_
    rw [show (A⁻¹+r⁻¹)-(B⁻¹+r⁻¹)=A⁻¹-B⁻¹ by ring]
    field_simp
  rw [hTerm,norm_div,norm_mul,← hB]
  refine (div_le_div_of_nonneg_right hDiff (by positivity)).trans ?_
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hBbound (show 0≤3*‖B‖ by positivity)
  nlinarith only [h]

theorem canonical_difference {ι : Type*} (F : ℂ → ℂ) (ρ : ι → ℂ) (m : ι → ℕ)
    (hc : canonicalLogDeriv F ρ m) (hρ : ∀ i, (ρ i).re=1/2) (σ t d : ℝ)
    (hσ : σ∈Icc (1/4:ℝ) 2) (hd : 0<d) (hd1 : d≤1)
    (hg : ∀ i, d≤|t-(ρ i).im|)
    (hL : F (point σ t) ≠ 0) (hR : F (point (5/2) t) ≠ 0)
    (hSum : Summable (fun i => (m i:ℝ)*(4/(4+(t-(ρ i).im)^2)))) :
    ‖logDeriv F (point σ t)-logDeriv F (point (5/2) t)‖ ≤
      (3/d:ℝ)*(∑' i, (m i:ℝ)*(4/(4+(t-(ρ i).im)^2))) := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨sL,eL⟩ := hc _ hL
  obtain ⟨sR,eR⟩ := hc _ hR
  let b (i : ι) := (m i:ℂ)*(term (ρ i) (point σ t)-term (ρ i) (point (5/2) t))
  have hb (i : ι) : ‖b i‖ ≤ (3/d:ℝ)*((m i:ℝ)*(4/(4+(t-(ρ i).im)^2))) := by
    unfold b
    rw [norm_mul,Complex.norm_natCast]
    convert mul_le_mul_of_nonneg_left (term_bound σ t d hσ hd hd1 (ρ i) (hρ i) (hg i)) (Nat.cast_nonneg (α:=ℝ) (m i))
      using 1 <;> ring
  have hs : Summable (fun i => ‖b i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hSum.mul_left _)
  have he : logDeriv F (point σ t)-logDeriv F (point (5/2) t) = ∑' i, b i := by
    rw [eL,eR]
    rw [show (c+(∑' i, (m i:ℂ)*term (ρ i) (point σ t)))-
        (c+(∑' i, (m i:ℂ)*term (ρ i) (point (5/2) t))) =
        (∑' i, (m i:ℂ)*term (ρ i) (point σ t))-
        (∑' i, (m i:ℂ)*term (ρ i) (point (5/2) t)) by abel,
      ← sL.tsum_sub sR]
    simp only [b,mul_sub]
  rw [he]
  apply (norm_tsum_le_tsum_norm hs).trans
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hb (hSum.mul_left _)


end GBLinnikSelbergHorizontalResolvent
#print axioms GBLinnikSelbergHorizontalResolvent.canonical_difference
