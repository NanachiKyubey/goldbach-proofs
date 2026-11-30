import GBLinnikMajorAnalyticCompactBetaFormula

namespace GBLinnikMajorAnalyticCompactBetaBounds
noncomputable section
open GBLinnikMajorAnalyticCompactBetaFormula
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)

lemma sin_pi_lower_near {x : ℝ} (hx : 0≤x) (hX : x≤101/1000) :
    (49/50)*Real.pi*x≤Real.sin (Real.pi*x) := by
  have hp := Real.pi_pos
  have hZ : Real.pi*x≤(8/25:ℝ) := by
    have h1 := mul_le_mul Real.pi_lt_d2.le hX hx (by norm_num : (0:ℝ)≤3.15)
    norm_num at h1
    linarith
  have hz0 : 0≤Real.pi*x := by positivity
  have hsq : (Real.pi*x)^2≤(8/25:ℝ)^2 := pow_le_pow_left₀ hz0 hZ 2
  have hh := Real.sin_ge_sub_cube hz0
  have hd := mul_nonneg hz0 (show 0≤(3/25:ℝ)-(Real.pi*x)^2 by nlinarith)
  nlinarith only [hh,hd]

lemma e_not_one_of_small {x : ℝ} (hx : 0<x) (hX : x<1) : e x≠1 := by
  intro he
  have hc := e_chord x
  rw [he,sub_self,norm_zero] at hc
  have hsin : 0<Real.sin (Real.pi*x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hX)])
  rw [abs_of_pos hsin] at hc
  linarith

/-- Power -6 sharp sufficient estimate in the near part of the discrete tail. -/
theorem low_tail_bound {N : ℕ} (hN : 1000≤N) {D β : ℝ}
    (hD : 1<D) (hβ : D/(N:ℝ)≤β) (hβ' : β≤1/10) :
    ‖discreteMain N β‖^2 ≤
      1/(4*(49/50)^6*Real.pi^2*(N:ℝ)^4*(1-1/D^2)^2*β^6) := by
  have hNp : 0<N := by omega
  have hNr : (1000:ℝ)≤N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hh : 0<1/(N:ℝ) := by positivity
  have hh' : 1/(N:ℝ)≤(1/1000:ℝ) := one_div_le_one_div_of_le (by norm_num) hNr
  have hβ0 : 0<β := lt_of_lt_of_le (by positivity) hβ
  have hm0 : 0<β-1/(N:ℝ) := by
    have h := div_lt_div_of_pos_right hD hn0
    linarith
  have hp0 : 0<β+1/(N:ℝ) := by positivity
  have hSin (x : ℝ) (hx : 0<x) (hu : x≤101/1000) :
      (49/50)*Real.pi*x≤|Real.sin (Real.pi*x)| :=
    (sin_pi_lower_near hx.le hu).trans (le_abs_self _)
  have hs1 := hSin β hβ0 (by linarith)
  have hs2 := hSin (β+1/(N:ℝ)) hp0 (by linarith)
  have hs3 := hSin (β-1/(N:ℝ)) hm0 (by linarith)
  have hP := disc_fraction_amplitude N hNp β
    (e_not_one_of_small hβ0 (by linarith))
    (e_not_one_of_small hp0 (by linarith))
    (e_not_one_of_small hm0 (by linarith))
  have hden : 2*((49/50)*Real.pi)^3*(1-1/D^2)*β^3 ≤
        2*(|Real.sin (Real.pi*β)| * |Real.sin (Real.pi*(β+1/N))| * |Real.sin (Real.pi*(β-1/N))|) := by
    have htemp := mul_le_mul (mul_le_mul hs1 hs2 (by positivity) (abs_nonneg _)) hs3 (by positivity) (by positivity)
    have hc : 1/(N:ℝ)≤β/D := by
      apply (le_div_iff₀ (by linarith : 0<D)).2
      rwa [one_div_mul_eq_div]
    have hcSq := pow_le_pow_left₀ hh.le hc 2
    have h1 : (1-1/D^2)*β^2 ≤ (β+1/(N:ℝ))*(β-1/(N:ℝ)) := by
      calc
        _ = β^2-(β/D)^2 := by rw [div_pow]; ring
        _ ≤ β^2-(1/(N:ℝ))^2 := by linarith only [hcSq]
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤2*((49/50)*Real.pi)^3*β by positivity)
    calc
      _ ≤ (2*((49/50)*Real.pi)^3*β)*((β+1/(N:ℝ))*(β-1/(N:ℝ))) := by
        convert h2 using 1 <;> ring
      _ ≤ _ := by
        have h3 := mul_le_mul_of_nonneg_left htemp (by norm_num : (0:ℝ)≤2)
        convert h3 using 1 <;> ring
  have hD2 : 1<(D:ℝ)^2 := by nlinarith only [hD,mul_pos (show 0<D-1 by linarith) (show 0<D+1 by linarith)]
  have hDpos : 0<1-1/D^2 := sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt (by norm_num) hD2)
  have hden0 : 0<2*((49/50)*Real.pi)^3*(1-1/D^2)*β^3 := by positivity
  have hnum : Real.sin (Real.pi/N)^2≤(Real.pi/N)^2 := Real.sin_sq_le_sq
  apply (pow_le_pow_left₀ (norm_nonneg _) (hP.trans
    (div_le_div_of_nonneg_right hnum (hden0.le.trans hden) |>.trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hden0 hden))) 2).trans_eq
  field_simp [ne_of_gt hDpos, hβ0.ne', Real.pi_ne_zero]
  <;> ring

lemma sin_pi_lower_far {x : ℝ} (hx : 1/16≤x) (hX : x≤15/16) :
    (1/8:ℝ)≤Real.sin (Real.pi*x) := by
  have aux {t : ℝ} (h0 : 1/16≤t) (ht : t≤1/2) :
      (1/8:ℝ)≤Real.sin (Real.pi*t) := by
    have hh := Real.mul_le_sin (x:=Real.pi*t) (by positivity : 0≤Real.pi*t)
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)])
    rw [div_mul_eq_mul_div] at hh
    have hPi : Real.pi≠0 := Real.pi_ne_zero
    calc
      _ ≤ 2*t := by linarith
      _ = (2/Real.pi)*(Real.pi*t) := by field_simp
      _ ≤ _ := by
        have hp : 0≤Real.pi*t := by positivity
        simpa only [div_mul_eq_mul_div] using hh
  by_cases h : x≤1/2
  · exact aux hx h
  · have he : Real.sin (Real.pi*x)=Real.sin (Real.pi*(1-x)) := by
      rw [show Real.pi*(1-x)=Real.pi-Real.pi*x by ring,Real.sin_pi_sub]
    rw [he]
    exact aux (by linarith) (by linarith)

theorem far_tail_bound {N : ℕ} (hN : 1000≤N) {β : ℝ}
    (hβ : 1/10≤β) (hβ' : β≤1/2) :
    ‖discreteMain N β‖^2 ≤ 17_000_000/(N:ℝ)^4 := by
  have hNp : 0<N := by omega
  have hNr : (1000:ℝ)≤N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hh : 0<1/(N:ℝ) := by positivity
  have hh' : 1/(N:ℝ)≤(1/1000:ℝ) := one_div_le_one_div_of_le (by norm_num) hNr
  have hP := disc_fraction_amplitude N hNp β
    (e_not_one_of_small (by linarith) (by linarith))
    (e_not_one_of_small (by linarith) (by linarith))
    (e_not_one_of_small (by linarith) (by linarith))
  have hSin {x : ℝ} (hx : 1/16≤x) (hu : x≤15/16) : (1/8:ℝ)≤|Real.sin (Real.pi*x)| :=
    (sin_pi_lower_far hx hu).trans (le_abs_self _)
  have hs1 := hSin (x:=β) (by linarith) (by linarith)
  have hs2 := hSin (x:=β+1/(N:ℝ)) (by linarith) (by linarith)
  have hs3 := hSin (x:=β-1/(N:ℝ)) (by linarith) (by linarith)
  have hden : 2*(1/8:ℝ)^3 ≤
        2*(|Real.sin (Real.pi*β)| * |Real.sin (Real.pi*(β+1/N))| * |Real.sin (Real.pi*(β-1/N))|) := by
    convert mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul hs1 hs2 (by norm_num) (by positivity)) hs3 (by norm_num) (by positivity)) (by norm_num : (0:ℝ)≤2) using 1
    ring
  have hnum₀ : Real.sin (Real.pi/N)^2≤(Real.pi/N)^2 := Real.sin_sq_le_sq
  have hnum : Real.sin (Real.pi/N)^2≤(4/(N:ℝ))^2 :=
    hnum₀.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right Real.pi_lt_four.le hn0.le) 2)
  have hden0 : 0<(2:ℝ)*(1/8)^3 := by norm_num
  have hA := hP.trans ((div_le_div_of_nonneg_right hnum (hden0.le.trans hden)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hden0 hden))
  have hB := pow_le_pow_left₀ (norm_nonneg _) hA 2
  apply hB.trans
  rw [div_pow,div_pow,div_pow]
  norm_num
  rw [← pow_mul]
  norm_num
  have hEq : (256:ℝ)/(N:ℝ)^4/(1/65536) = 16777216/(N:ℝ)^4 := by ring
  rw [hEq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num


end
end GBLinnikMajorAnalyticCompactBetaBounds
#print axioms GBLinnikMajorAnalyticCompactBetaBounds.low_tail_bound

#print axioms GBLinnikMajorAnalyticCompactBetaBounds.far_tail_bound
