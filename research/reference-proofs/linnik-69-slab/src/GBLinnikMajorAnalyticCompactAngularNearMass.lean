import GBLinnikMajorAnalyticCompactAngularTailZones

open MeasureTheory Set
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikFourier GBLinnikMajorAnalyticCompactBetaFormula GBLinnikMajorAnalyticCompactBetaBounds
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)

noncomputable section
set_option maxHeartbeats 1000000

private lemma very_near_sin {x : ℝ} (hx : 0≤x) (hX : x≤1/1000) :
    (99999/100000:ℝ)*Real.pi*x≤|Real.sin (Real.pi*x)| := by
  have hx' : 0≤Real.pi*x := by positivity
  have hZ : Real.pi*x≤1/300 :=
    (mul_le_mul Real.pi_lt_d2.le hX hx (by norm_num)).trans (by norm_num)
  have hZ' : (Real.pi*x)^2≤(1/300:ℝ)^2 := pow_le_pow_left₀ hx' hZ 2
  have ht := Real.sin_ge_sub_cube hx'
  have hR : 0≤(6/100000:ℝ)-(Real.pi*x)^2 := by linarith
  have hM := mul_nonneg hR hx'
  refine (show (99999/100000:ℝ)*Real.pi*x≤Real.sin (Real.pi*x) by nlinarith only [hM,ht]).trans (le_abs_self _)

private lemma halfNear_osc_bound {u : ℝ} (hu : 1≤u) :
    ‖1-e u‖≤2*Real.pi*(u-1) := by
  have hU : e u=e (u-1) := by
    calc
      e u = e ((u-1)+1) := congrArg e (by ring)
      _ = e (u-1) := by rw [e_add,e_one,mul_one]
  rw [hU,norm_sub_rev,e]
  simpa [abs_of_nonneg (sub_nonneg.mpr hu)] using wave_chord_le 1 (u-1)

/-- Pointwise zone-2 bound after cancellation of the removable pole at
Nβ=1. The constant 1.001 is the directed replay's constant. -/
theorem near_mass_point {N : ℕ} (hN : 10^20≤N) {β : ℝ}
    (hβ : 1/(N:ℝ)<β) (hβ' : β≤2/(N:ℝ)) :
    rho N β ≤ 1.001/(4*(N:ℝ)^2*β^2*(β+1/N)^2) := by
  let k : ℝ := 99999/100000
  let t : ℝ := 1/(N:ℝ)
  have hn : 0<N := by omega
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have hN0 : (10000:ℝ)≤N := by exact_mod_cast (show 10000≤N by omega)
  have ht : 0<t := by unfold t; positivity
  have ht0 : t≤(1/10000:ℝ) := by
    unfold t
    exact one_div_le_one_div_of_le (by norm_num) hN0
  change t<β at hβ
  have hB : β≤2*t := by simpa only [t,mul_one_div] using hβ'
  have hB0 : 0<β := ht.trans hβ
  have hBm : 0<β-t := sub_pos.mpr hβ
  have hBp : 0<β+t := by positivity
  have hP := disc_fraction N hn β
    (e_not_one_of_small hB0 (by linarith))
    (e_not_one_of_small (show 0<β+1/(N:ℝ) from hBp) (by change β+t<1; linarith))
    (e_not_one_of_small (show 0<β-1/(N:ℝ) from hBm) (by change β-t<1; linarith))
  have hSin (x : ℝ) (h0 : 0≤x) (h1 : x≤1/1000) :
      k*Real.pi*x≤|Real.sin (Real.pi*x)| := very_near_sin h0 h1
  have hs1 := hSin β hB0.le (by linarith)
  have hs2 := hSin (β+t) hBp.le (by linarith)
  have hs3 := hSin (β-t) hBm.le (by linarith)
  have hDen : (k*Real.pi)^3*β*(β+t)*(β-t)≤
      |Real.sin (Real.pi*β)| * |Real.sin (Real.pi*(β+t))| * |Real.sin (Real.pi*(β-t))| := by
    convert mul_le_mul (mul_le_mul hs1 hs2 (by positivity : 0≤k*Real.pi*(β+t)) (abs_nonneg _))
      hs3 (by positivity : 0≤k*Real.pi*(β-t)) (by positivity) using 1 <;> ring
  have hDen0 : 0<(k*Real.pi)^3*β*(β+t)*(β-t) := by unfold k; positivity
  have hS : Real.sin (Real.pi*t)^2≤(Real.pi*t)^2 := Real.sin_sq_le_sq
  have hV : 1≤(N:ℝ)*β := by
    have he := (div_lt_iff₀ hn').1 hβ
    linarith
  have h1 : ‖1-e β^N‖≤2*Real.pi*((N:ℝ)*β-1) := by
    rw [← e_n_mul]
    exact halfNear_osc_bound hV
  have h2 : ‖1+e β‖≤2 := by simpa only [e_norm,norm_one,one_add_one_eq_two] using norm_add_le (1:ℂ) (e β)
  have hF : ‖discreteMain N β‖ ≤
      (Real.pi*t)^2*(2*Real.pi*((N:ℝ)*β-1))*2/
        (8*((k*Real.pi)^3*β*(β+t)*(β-t))) := by
    rw [hP,norm_div]
    simp only [norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (Real.sin (Real.pi/(N:ℝ))))]
    simp_rw [e_chord]
    have hp : 0≤2*Real.pi*((N:ℝ)*β-1) := by have := sub_nonneg.mpr hV; positivity
    have hs0 : Real.sin (Real.pi/(N:ℝ))^2≤(Real.pi*t)^2 := by
      simpa only [t,mul_one_div] using hS
    have hNumer := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hp)
      hs0 (sq_nonneg _) (by positivity)
    have hDe := mul_le_mul_of_nonneg_left hDen (by norm_num : (0:ℝ)≤8)
    have hDe' : 0<8*((k*Real.pi)^3*β*(β+t)*(β-t)) := by positivity
    apply div_le_div₀ _ _ hDe' _
    · positivity
    · convert hNumer using 1 <;> ring
    · convert hDe using 1 <;> unfold t <;> ring
  have htN : (N:ℝ)*t=1 := by unfold t; field_simp
  have he : (Real.pi*t)^2*(2*Real.pi*((N:ℝ)*β-1))*2/
        (8*((k*Real.pi)^3*β*(β+t)*(β-t))) = 1/(2*k^3*(N:ℝ)*β*(β+t)) := by
    rw [show (N:ℝ)*β-1=(N:ℝ)*(β-t) by linarith only [htN]]
    have hp : Real.pi≠0 := Real.pi_ne_zero
    have hk : k≠0 := by unfold k; norm_num
    field_simp [hp,hk,hB0.ne',hBp.ne',hBm.ne',hn'.ne']
    unfold t
    field_simp
    <;> ring
  have hF' := pow_le_pow_left₀ (norm_nonneg _) (hF.trans_eq he) 2
  unfold rho
  apply hF'.trans
  have hK : 1/k^6 ≤ (1.001:ℝ) := by unfold k; norm_num
  have hDen' : 0≤4*(N:ℝ)^2*β^2*(β+1/N)^2 := by positivity
  have hK' := div_le_div_of_nonneg_right hK hDen'
  convert hK' using 1
  unfold t
  field_simp
  <;> ring

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.near_mass_point
