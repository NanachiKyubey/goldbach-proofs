import GBLinnikSelbergMellinIBP
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Set
open Real
namespace GBLinnikSelbergMainMass

noncomputable section

def taper (δ u : ℝ) : ℝ := sin (π*u)^2 * sin (π*(u+δ))^2

private theorem taper_cont (δ : ℝ) : Continuous (taper δ) := by unfold taper; fun_prop

private theorem taper_identity (δ u : ℝ) :
    taper δ u = 1/4 + cos (2*π*δ)/8 - cos (2*π*u)/4 -
      cos (2*π*u+2*π*δ)/4 + cos (4*π*u+2*π*δ)/8 := by
  unfold taper
  rw [sin_sq_eq_half_sub, sin_sq_eq_half_sub]
  rw [show 2 * (π*u) = 2*π*u by ring, show 2*(π*(u+δ)) = 2*π*u+2*π*δ by ring]
  have hh := cos_add_cos (2*π*u + (2*π*u+2*π*δ)) (2*π*u - (2*π*u+2*π*δ))
  rw [show (2*π*u + (2*π*u+2*π*δ) + (2*π*u - (2*π*u+2*π*δ)))/2 = 2*π*u by ring,
      show (2*π*u + (2*π*u+2*π*δ) - (2*π*u - (2*π*u+2*π*δ)))/2 = 2*π*u+2*π*δ by ring,
      show 2*π*u + (2*π*u+2*π*δ) = 4*π*u+2*π*δ by ring,
      show 2*π*u - (2*π*u+2*π*δ) = -(2*π*δ) by ring, cos_neg] at hh
  linarith

private theorem full_mass (δ : ℝ) :
    (∫ u in (0:ℝ)..1, taper δ u) = 3/8 - sin (π*δ)^2/4 := by
  let c : ℝ := 1/4 + cos (2*π*δ)/8
  let b : ℝ := 2*π*δ
  let F : ℝ → ℝ := fun u =>
    c*u - sin ((2*π)*u)/(8*π) - sin ((2*π)*u+b)/(8*π) +
      sin ((4*π)*u+b)/(32*π)
  have derivative (u : ℝ) : HasDerivAt F (taper δ u) u := by
    have h2 := (hasDerivAt_id u).const_mul (2*π)
    have h4 := (hasDerivAt_id u).const_mul (4*π)
    have h := ((((hasDerivAt_id u).const_mul c).sub (h2.sin.div_const (8*π))).sub
       ((h2.add_const b).sin.div_const (8*π))).add ((h4.add_const b).sin.div_const (32*π))
    convert h using 1
    · rfl
    · simp only [id_eq, mul_one]
      rw [taper_identity]
      dsimp [c,b]
      field_simp [pi_ne_zero]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => derivative u)
    ((taper_cont δ).intervalIntegrable 0 1)]
  have h4 : sin (4*π+b) = sin b := by
    rw [show 4*π+b=b+2*(2*π) by ring]
    exact sin_add_nat_mul_two_pi b 2
  have h2 : sin (2*π+b) = sin b := by rw [add_comm]; exact sin_add_two_pi b
  have hs : sin (2*π) = 0 := by simp
  dsimp [F]
  simp only [mul_one, mul_zero, zero_add, h2, h4, hs, sin_zero]
  dsimp [c]
  rw [show 2*π*δ = 2*(π*δ) by ring, cos_two_mul]
  nlinarith only [sin_sq_add_cos_sq (π*δ)]

theorem truncated_mass_upper {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1) :
    (∫ u in (0:ℝ)..(1-δ), taper δ u) ≤ 3/8 := by
  have h0 : (0:ℝ)≤1-δ := by linarith
  have h1 : 1-δ≤(1:ℝ) := by linarith
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((taper_cont δ).intervalIntegrable 0 (1-δ))
    ((taper_cont δ).intervalIntegrable (1-δ) 1)
  rw [full_mass] at hh
  have ht : 0≤∫ u in (1-δ)..(1:ℝ), taper δ u :=
    intervalIntegral.integral_nonneg h1 (fun u _ => by unfold taper; positivity)
  linarith only [hh,ht,sq_nonneg (sin (π*δ))]

/-- The truncation [0,1−δ] retains the advertised lower main mass. -/
theorem truncated_mass_lower {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) :
    (3:ℝ)/8 - π^2*δ^2/4 ≤ ∫ u in (0:ℝ)..(1-δ), taper δ u := by
  let x := π*δ
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxpi : x ≤ π := by dsimp [x]; nlinarith [mul_nonneg pi_pos.le (show 0≤1-δ by linarith)]
  have hs2 : sin (x/2)^2 ≤ (x/2)^2 := sin_sq_le_sq
  have hc : 0 ≤ cos (x/2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hsmall0 : 0 ≤ sin (x/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hlarge : δ ≤ sin (x/2) := by
    have h := mul_le_sin (show 0 ≤ x/2 by positivity) (by linarith : x/2 ≤ π/2)
    have heq : 2/π*(x/2) = δ := by dsimp [x]; field_simp
    exact heq ▸ h
  have hsurplus : x^2 - sin x^2 ≥ π^2 * δ^4 := by
    have hh := mul_le_mul_of_nonneg_right hs2 (sq_nonneg (cos (x/2)))
    have hidentity := sin_sq_add_cos_sq (x/2)
    have hh' : sin x^2 ≤ x^2 * cos (x/2)^2 := by
      conv_lhs => rw [show x = 2*(x/2) by ring, sin_two_mul]
      nlinarith only [hh]
    have hδ2 := pow_le_pow_left₀ hδ hlarge 2
    have hm := mul_le_mul_of_nonneg_left hδ2 (sq_nonneg x)
    have hr : x^2 * δ^2 = π^2*δ^4 := by dsimp [x]; ring
    rw [hr] at hm
    have hh'' := congrArg (fun t : ℝ => x^2*t) hidentity
    nlinarith only [hh',hm,hh'']
  have htail : (∫ u in (1-δ)..1, taper δ u) ≤ π^4*δ^5/16 := by
    have hle : (1-δ:ℝ) ≤ 1 := by linarith
    calc
      _ ≤ ∫ u in (1-δ)..1, π^4*δ^4/16 := by
        apply intervalIntegral.integral_mono_on hle ( (taper_cont δ).intervalIntegrable (1-δ) 1)
          (by simp : IntervalIntegrable (fun _ : ℝ => π^4*δ^4/16) volume (1-δ) 1)
        intro u hu
        let v := 1-u
        have hv : 0 ≤ v := by dsimp [v]; linarith [hu.2]
        have hvd : v ≤ δ := by dsimp [v]; linarith [hu.1]
        have he1 : sin (π*u) = sin (π*v) := by
          rw [show π*u=π-π*v by dsimp [v]; ring, sin_pi_sub]
        have he2 : sin (π*(u+δ)) = -sin (π*(δ-v)) := by
          rw [show π*(u+δ)=π*(δ-v)+π by dsimp [v]; ring, sin_add_pi]
        unfold taper
        rw [he1,he2, neg_sq]
        calc
          _ ≤ (π*v)^2 * (π*(δ-v))^2 :=
            mul_le_mul sin_sq_le_sq sin_sq_le_sq (sq_nonneg _) (sq_nonneg _)
          _ = π^4 * (v*(δ-v))^2 := by ring
          _ ≤ π^4 * (δ^2/4)^2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply pow_le_pow_left₀ (mul_nonneg hv (sub_nonneg.mpr hvd)) _ 2
            nlinarith [sq_nonneg (v-δ/2)]
          _ = _ := by ring
      _ = _ := by simp; ring
  have hπδ : π^2*δ ≤ 4 := by
    have hπ2 : π^2 ≤ 16 := by nlinarith [pi_le_four, pi_pos]
    have hh := mul_le_mul hπ2 hδ' hδ (by norm_num : (0:ℝ)≤16)
    norm_num at hh
    exact hh
  have htail' : π^4*δ^5/16 ≤ π^2*δ^4/4 := by
    have hh := mul_le_mul_of_nonneg_right hπδ (show 0 ≤ π^2*δ^4/16 by positivity)
    nlinarith only [hh]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((taper_cont δ).intervalIntegrable 0 (1-δ))
    ((taper_cont δ).intervalIntegrable (1-δ) 1)
  rw [full_mass] at hadd
  dsimp [x] at hsurplus
  nlinarith only [hadd, hsurplus, htail.trans htail']

/-- Direct adapter to the pole term of the shifted Mellin formula. -/
theorem mellin_one_re (δ : ℝ) :
    (GBLinnikSelbergMellinIBP.mellin δ 1).re =
      ∫ u in (0:ℝ)..(1-δ), taper δ u := by
  unfold GBLinnikSelbergMellinIBP.mellin
  simp only [sub_self, GBLinnikSelbergMellinIBP.pw, Complex.cpow_zero, mul_one,
    GBLinnikSelbergMellinIBP.f, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rfl

theorem effective_mellin_main_lower {δ N : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ (101:ℝ)/800)
    (hN : 0 ≤ N) :
    (3/8 * (1 - 2*π^2*δ^2/3))*N ≤ N * (GBLinnikSelbergMellinIBP.mellin δ 1).re := by
  rw [mellin_one_re, show 3/8 * (1 - 2*π^2*δ^2/3) = 3/8 - π^2*δ^2/4 by ring, mul_comm _ N]
  exact mul_le_mul_of_nonneg_left (truncated_mass_lower hδ (by linarith)) hN

theorem taper_nonneg (δ u : ℝ) : 0 ≤ taper δ u := by unfold taper; positivity

theorem taper_le_one (δ u : ℝ) : taper δ u ≤ 1 := by
  unfold taper
  have ha : sin (π*u)^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (π*u), sq_nonneg (cos (π*u))]
  have hb : sin (π*(u+δ))^2 ≤ 1 := by
    nlinarith [sin_sq_add_cos_sq (π*(u+δ)), sq_nonneg (cos (π*(u+δ)))]
  exact (mul_le_mul ha hb (sq_nonneg _) (by norm_num)).trans_eq (by ring)

theorem effective_mellin_main_pos {δ N : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ (101:ℝ)/800)
    (hN : 0 < N) :
    0 < N * (GBLinnikSelbergMellinIBP.mellin δ 1).re := by
  refine lt_of_lt_of_le (mul_pos ?_ hN) (effective_mellin_main_lower hδ hδ' hN.le)
  have hπ2 : π^2 ≤ 16 := by nlinarith [pi_le_four, pi_pos]
  have hδ2 := pow_le_pow_left₀ hδ hδ' 2
  have hb := mul_le_mul hπ2 hδ2 (sq_nonneg δ) (by norm_num : (0:ℝ) ≤ 16)
  nlinarith only [hb]

end
end GBLinnikSelbergMainMass

#print axioms GBLinnikSelbergMainMass.truncated_mass_lower

#print axioms GBLinnikSelbergMainMass.effective_mellin_main_lower
