import GBLinnikSelbergQuarterKernel

open Complex
noncomputable section
namespace GBLinnikSelbergMellinStrip
open GBLinnikSelbergQuarterKernel GBLinnikSelbergMellinIBP

def point (σ t : ℝ) : ℂ := (σ:ℂ)+(t:ℂ)*I

theorem kernel_cauchy {δ σ : ℝ} (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (hσ : 1/4≤σ) (t : ℝ) :
    ‖mellin δ (point σ t)‖ ≤ 31/(1+t^2) := by
  let pt := point σ t
  change ‖mellin δ pt‖ ≤ _
  have hRe : pt.re = σ := by simp [pt,point,mul_re]
  have hRe' : (pt+1).re = σ+1 := by simp [add_re,hRe]
  have hIm : pt.im = t := by simp [pt,point,mul_im]
  have hIm' : (pt+1).im = t := by simp [add_im,hIm]
  have h := mellin_envelope hδ₁ (s:=pt) (by rw [hRe]; linarith)
  have e0 := moment_le_const hδ₀ hδ₁ (f δ) (by unfold f; fun_prop)
    (σ:=σ-1) (C:=1) (by linarith) (by norm_num) (norm_f_le δ)
  have e2 := moment_le_const hδ₀ hδ₁ (f2 δ) (by unfold f2; fun_prop)
    (σ:=σ+1) (C:=6*Real.pi^2) (by linarith) (by positivity) (norm_f2_le δ)
  have b0 : ‖mellin δ (pt)‖ ≤ 4 := by
    have he := h.trans (min_le_left _ _)
    rw [hRe] at he
    refine he.trans (e0.trans ?_)
    apply (div_le_iff₀ (by linarith : 0<σ-1+1)).mpr
    linarith
  have b2 : ‖mellin δ (pt)‖ * t^2 ≤ 27 := by
    have he := (h.trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [hRe] at he
    have hp : 0<‖pt‖ := by
      apply norm_pos_iff.mpr
      intro hh; rw [hh,zero_re] at hRe; norm_num at hRe; linarith
    have hp' : 0<‖pt+1‖ := by
      apply norm_pos_iff.mpr
      intro hh; rw [hh,zero_re] at hRe'; norm_num at hRe'; linarith
    have hh := (le_div_iff₀ (mul_pos hp hp')).mp he
    have hP := abs_im_le_norm (pt)
    have hP' := abs_im_le_norm (pt+1)
    rw [hIm] at hP
    rw [hIm'] at hP'
    have ht : t^2 ≤ ‖pt‖*‖pt+1‖ := by
      simpa [← pow_two, sq_abs] using mul_le_mul hP hP' (abs_nonneg t) hp.le
    refine ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans hh).trans (e2.trans ?_)
    have hi := Real.pi_lt_d4
    have hpπ := Real.pi_pos
    have hi2 : Real.pi^2 ≤ (22/7:ℝ)^2 := by gcongr; linarith
    calc
      _ ≤ 6*Real.pi^2/(5/4+1) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        linarith
      _ ≤ 6*(22/7:ℝ)^2/(5/4+1) := by gcongr
      _ ≤ _ := by norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [b0,b2]
end GBLinnikSelbergMellinStrip
#print axioms GBLinnikSelbergMellinStrip.kernel_cauchy
