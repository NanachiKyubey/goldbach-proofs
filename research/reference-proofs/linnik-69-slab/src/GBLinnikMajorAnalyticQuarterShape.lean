import GBLinnikMajorAnalyticQuarterIntegral

open Complex
namespace GBLinnikMajorAnalyticQuarterShape
open GBLinnikMajorAnalyticQuarterIntegral GBLinnikMajorAnalyticQuarterMoments
noncomputable section

def T (z : ℂ) : ℝ := ‖z‖/z.re

lemma T_ge_one {z : ℂ} (hz : 0<z.re) : 1≤T z :=
  (le_div_iff₀ hz).mpr (by simpa using Complex.re_le_norm z)

lemma delta_ge_invT {z : ℂ} (hz : 0<z.re) {e : ℝ} (he : e=1 ∨ e= -1) :
    (T z)⁻¹≤delta z e := by
  have hnz : z≠0 := by intro h; simp [h] at hz
  have hδ := delta_pos hz he
  have h := Real.sin_le hδ.le
  have ht : Real.sin (delta z e) = (T z)⁻¹ := by
    unfold delta T
    rw [Real.sin_pi_div_two_sub,inv_div]
    rcases he with rfl|rfl <;> simp [mul_neg,Real.cos_neg,Complex.cos_arg hnz]
  rwa [ht] at h

def logFactor (z : ℂ) (q c A : ℝ) :=
  A+(9/2)*(Real.log (q*(4+(3/4)*T z))+1+c)

lemma logFactor_nonneg {z : ℂ} (hz : 0<z.re) {q c A : ℝ}
    (hq : 1≤q) (hc : 0≤c) (hA : 0≤A) :
    0≤logFactor z q c A := by
  have hL := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq
    (show 1≤4+(3/4)*T z by linarith [T_ge_one hz]))
  unfold logFactor
  linarith

lemma half_le_common {z : ℂ} (hz : 0<z.re) {e q c A : ℝ} (he : e=1 ∨ e= -1)
    (hq : 1≤q) (hc : 0≤c) (hA : 0≤A) :
    boundHalf z e q c A ≤ (4*‖z‖^(-(1/4:ℝ))) * M (delta z e)*logFactor z q c A := by
  have hδ := delta_pos hz he
  have ht : 0<T z := lt_of_lt_of_le zero_lt_one (T_ge_one hz)
  have hr := inv_anti₀ (inv_pos.mpr ht) (delta_ge_invT hz he)
  rw [inv_inv] at hr
  have hb : 4+3/(4*delta z e) ≤ 4+(3/4)*T z := by
    rw [show (3:ℝ)/(4*delta z e)=(3/4)*(delta z e)⁻¹ by ring]
    linarith
  have hq0 : 0<q := by linarith
  have hL := Real.log_le_log (show 0<q*(4+3/(4*delta z e)) by positivity)
    (mul_le_mul_of_nonneg_left hb hq0.le)
  have hΓ : 0≤Real.Gamma (3/4) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hM : 0≤M (delta z e) := by unfold M; positivity
  unfold boundHalf logFactor
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

lemma M_le {b x : ℝ} (hb : 0<b) (hx : b⁻¹≤x) :
    M b ≤ x^(3/4:ℝ)*Real.Gamma (3/4) := by
  unfold M
  rw [one_div]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (inv_nonneg.mpr hb.le) hx (by norm_num))
    (Real.Gamma_pos_of_pos (by norm_num)).le

/-- Whole-line majorant in the scale and angle used by the dyadic certificate.
Use the two one-sided envelopes sharply: one has decay at least π/2,
and the slower one has decay at least Re z / |z|. -/
theorem shape {z : ℂ} (hz : 0<z.re) {q c A : ℝ} (hq : 1≤q) (hc : 0≤c) (hA : 0≤A) :
    (boundHalf z 1 q c A+boundHalf z (-1) q c A)/(2*Real.pi) ≤
      (4/(2*Real.pi))*Real.Gamma (3/4)*z.re^(-(1/4:ℝ)) *
       ((T z)^(1/2:ℝ)+(2/Real.pi)^(3/4:ℝ))*logFactor z q c A := by
  have hP := half_le_common hz (e:=1) (Or.inl rfl) hq hc hA
  have hN := half_le_common hz (e:=-1) (Or.inr rfl) hq hc hA
  have hbP := delta_pos hz (e:=1) (Or.inl rfl)
  have hbN := delta_pos hz (e:=-1) (Or.inr rfl)
  have hT : 0<T z := lt_of_lt_of_le zero_lt_one (T_ge_one hz)
  have htP := inv_anti₀ (inv_pos.mpr hT) (delta_ge_invT hz (e:=1) (Or.inl rfl))
  have htN := inv_anti₀ (inv_pos.mpr hT) (delta_ge_invT hz (e:=-1) (Or.inr rfl))
  rw [inv_inv] at htP htN
  have hMs : M (delta z 1)+M (delta z (-1)) ≤
      ((T z)^(3/4:ℝ)+(2/Real.pi)^(3/4:ℝ))*Real.Gamma (3/4) := by
    rw [add_mul]
    by_cases h : 0≤z.arg
    · have h' : Real.pi/2≤delta z (-1) := by unfold delta; linarith
      have hi := inv_anti₀ (show 0<Real.pi/2 by positivity) h'
      rw [show (Real.pi/2)⁻¹=2/Real.pi by ring] at hi
      exact add_le_add (M_le hbP htP) (M_le hbN hi)
    · have h' : Real.pi/2≤delta z 1 := by unfold delta; linarith
      have hi := inv_anti₀ (show 0<Real.pi/2 by positivity) h'
      rw [show (Real.pi/2)⁻¹=2/Real.pi by ring] at hi
      exact (add_le_add (M_le hbP hi) (M_le hbN htN)).trans_eq (add_comm _ _)
  have hl := logFactor_nonneg hz hq hc hA
  have hΓ : 0≤Real.Gamma (3/4) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hn : 0<‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hRe : z.re≤‖z‖ := Complex.re_le_norm z
  have hpow : ‖z‖^(-(1/4:ℝ)) ≤ z.re^(-(1/4:ℝ)) := by
    rw [Real.rpow_neg hn.le,Real.rpow_neg hz.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hz _) (Real.rpow_le_rpow hz.le hRe (by norm_num))
  have htEq : ‖z‖^(-(1/4:ℝ))*(T z)^(3/4:ℝ) =
      z.re^(-(1/4:ℝ))*(T z)^(1/2:ℝ) := by
    have hh : ‖z‖ = z.re*T z := by unfold T; field_simp
    nth_rewrite 1 [hh]
    rw [Real.mul_rpow hz.le hT.le,mul_assoc,← Real.rpow_add hT]
    norm_num
  have hCommon : ‖z‖^(-(1/4:ℝ))*((T z)^(3/4:ℝ)+(2/Real.pi)^(3/4:ℝ)) ≤
      z.re^(-(1/4:ℝ))*((T z)^(1/2:ℝ)+(2/Real.pi)^(3/4:ℝ)) := by
    rw [mul_add,mul_add,htEq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow (by positivity))
  have hsum := (add_le_add hP hN).trans_eq (show
    (4*‖z‖^(-(1/4:ℝ)))*M (delta z 1)*logFactor z q c A +
      (4*‖z‖^(-(1/4:ℝ)))*M (delta z (-1))*logFactor z q c A =
      (4*‖z‖^(-(1/4:ℝ)))*(M (delta z 1)+M (delta z (-1)))*logFactor z q c A by ring)
  calc
    _ ≤ ((4*‖z‖^(-(1/4:ℝ)))*(M (delta z 1)+M (delta z (-1)))*logFactor z q c A)/(2*Real.pi) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ ((4*‖z‖^(-(1/4:ℝ)))*(((T z)^(3/4:ℝ)+(2/Real.pi)^(3/4:ℝ))*Real.Gamma (3/4))*logFactor z q c A)/(2*Real.pi) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMs (by positivity)) hl) (by positivity)
    _ = ((4/(2*Real.pi))*Real.Gamma (3/4)*logFactor z q c A)*
        (‖z‖^(-(1/4:ℝ))*((T z)^(3/4:ℝ)+(2/Real.pi)^(3/4:ℝ))) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hCommon (show
        0≤(4/(2*Real.pi))*Real.Gamma (3/4)*logFactor z q c A by positivity)
      convert hh using 1 <;> ring

end
end GBLinnikMajorAnalyticQuarterShape
#print axioms GBLinnikMajorAnalyticQuarterShape.shape
