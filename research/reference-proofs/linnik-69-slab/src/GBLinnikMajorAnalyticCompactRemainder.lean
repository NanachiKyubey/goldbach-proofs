import GBLinnikMajorAnalyticCompactCertified

open Complex MeasureTheory Set Filter
namespace GBLinnikMajorAnalyticCompactRemainder
open GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactProfile
open GBLinnikMajorAnalyticCompactGamma
open GBLinnikMajorAnalyticPoissonActual (D six_le_D)
open GBLinnikMajorAnalyticCompactSlice (energyScale)
open GBLinnikMajorAnalyticQuarterCert (pref)
noncomputable section

lemma shell_scale {q : ℕ} [NeZero q] {U : ℝ} (hU : 60≤U) (v : ℝ) :
    √(ell U v)*D q (ell U v) 0 ≤ √U*D q U 0*profile U v := by
  have hE := energy_growth (q:=q) hU v
  have hU0 : 0≤U := by linarith
  have hE0 : 0≤ell U v := hU0.trans (ell_ge U v)
  have hD := six_le_D (q:=q) hU (by norm_num : (0:ℝ)≤0)
  have hDl := six_le_D (q:=q) (hU.trans (ell_ge U v)) (by norm_num : (0:ℝ)≤0)
  have hP := profile_pos hU0 v
  apply (pow_le_pow_iff_left₀ (show 0≤√(ell U v)*D q (ell U v) 0 by positivity)
    (show 0≤√U*D q U 0*profile U v by positivity) (by decide : (2:ℕ)≠0)).mp
  unfold energyScale at hE
  rw [mul_pow,mul_pow,Real.sq_sqrt hE0,mul_pow,Real.sq_sqrt hU0]
  nlinarith only [hE]

lemma pref_pos : 0<pref := by unfold pref; positivity

lemma row_envelope {q : ℕ} [NeZero q] {W u A d : ℝ}
    (hW : 60≤W) (hu : |u|≤W) (hA : 0≤A) (hd : 0≤d) (hs : A+(9/2)*d≤27) :
    (1+√|u|)*(A+(9/2)*(Real.log ((q:ℝ)*(|u|+5))+1+d)) ≤
      (21/2)*√W*D q W 0 := by
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ)<q := by linarith
  have hW0 : 0<W := by linarith
  have hD := six_le_D (q:=q) hW (by norm_num : (0:ℝ)≤0)
  have hLog1 : Real.log ((q:ℝ)*(|u|+5)) ≤ Real.log ((q:ℝ)*(W+5)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hq0.le)
  have hF : Real.log ((q:ℝ)*(W+5)) ≤ Real.log ((q:ℝ)*W)+1 := by
    have hW' : (q:ℝ)*(W+5)=((q:ℝ)*W)*(1+5/W) := by field_simp <;> ring
    rw [hW',Real.log_mul (by positivity) (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show 0<1+5/W by positivity)
    have hDiv : 5/W≤1 := (div_le_iff₀ hW0).2 (by linarith)
    linarith
  have hC : A+(9/2)*(Real.log ((q:ℝ)*(|u|+5))+1+d) ≤ 9*D q W 0 := by
    unfold D at *
    linarith
  have hS : 6≤√W := by
    exact (Real.le_sqrt (by norm_num) hW0.le).2 (by linarith)
  calc
    _ ≤ (1+√|u|)*(9*D q W 0) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ ≤ ((7/6)*√W)*(9*D q W 0) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_le_sqrt hu]) (by positivity)
    _ = _ := by ring

lemma frequency_abs_le {N : ℕ} (hN : 0<N) {L U β v : ℝ}
    (hβ : β∈Ioc (-L) L) (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    |frequency (paramN N) β v|≤ell U v := by
  have hlam : 0<paramN N := by unfold paramN; positivity
  have hB : |β|≤L := abs_le.mpr ⟨hβ.1.le,hβ.2⟩
  have hK : 0≤2*Real.pi/paramN N := by positivity
  unfold frequency
  calc
    _ ≤ |-(2*Real.pi/paramN N)*β|+|shiftRate*v| := abs_sub _ _
    _ = (2*Real.pi/paramN N)*|β|+shiftRate*|v| := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hK,abs_of_pos shiftRate_pos]
    _ ≤ (2*Real.pi*L/paramN N)+shiftRate*|v| := by
      have h := mul_le_mul_of_nonneg_left hB hK
      convert add_le_add_right h (shiftRate*|v|) using 1 <;> ring
    _ ≤ _ := ell_covers hV

/-- Full transformed remainder, including the Fourier tails, controlled with
the same finite transform mass profile as the spectral estimate. -/
theorem transformed_pointwise {q N : ℕ} [NeZero q] (hN : 0<N)
    {L U β A d : ℝ} (hU : 60≤U) (hβ : β∈Ioc (-L) L)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    (hA : 0≤A) (hd : 0≤d) (hs : A+(9/2)*d≤27)
    (R : ℝ → ℂ)
    (hR : ∀ v, let u := frequency (paramN N) β v
      ‖R v‖ ≤ pref*(paramN N)^(-(1/4:ℝ))*(1+√|u|)*
        (A+(9/2)*(Real.log ((q:ℝ)*(|u|+5))+1+d)))
    (hI : Integrable fun v => J v*R v) :
    ‖∫ v, J v*R v‖ ≤ (21/2)*pref*(paramN N)^(-(1/4:ℝ))*√U*D q U 0*2.088 := by
  let C := (21/2)*pref*(paramN N)^(-(1/4:ℝ))*√U*D q U 0
  have hlam : 0<paramN N := by unfold paramN; positivity
  have hD := six_le_D (q:=q) hU (by norm_num : (0:ℝ)≤0)
  have hC : 0≤C := by unfold C; positivity [pref_pos]
  have hm := weighted_mass hU GBLinnikCompactL1.kernel_l1_numeric
  have hX (v : ℝ) : ‖R v‖≤C*profile U v := by
    have t := row_envelope (q:=q) (hU.trans (ell_ge U v)) (frequency_abs_le (v:=v) hN hβ hV) hA hd hs
    have hY := shell_scale (q:=q) hU v
    have hpre : 0≤pref*(paramN N)^(-(1/4:ℝ)) := by positivity [pref_pos]
    calc
      _ ≤ _ := hR v
      _ ≤ pref*(paramN N)^(-(1/4:ℝ))*((21/2)*√(ell U v)*D q (ell U v) 0) := by
        convert mul_le_mul_of_nonneg_left t hpre using 1 <;> ring
      _ ≤ _ := by
        unfold C
        convert mul_le_mul_of_nonneg_left hY (show 0≤(21/2)*pref*(paramN N)^(-(1/4:ℝ)) by positivity [pref_pos]) using 1 <;> ring
  calc
    _ ≤ ∫ v, ‖J v*R v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, C*(‖J v‖*profile U v) := by
      apply integral_mono hI.norm (hm.1.const_mul C)
      intro v
      change ‖J v*R v‖ ≤ C*(‖J v‖*profile U v)
      rw [norm_mul, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hX v) (norm_nonneg _)
    _ ≤ C*2.088 := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hm.2 hC

end
end GBLinnikMajorAnalyticCompactRemainder
#print axioms GBLinnikMajorAnalyticCompactRemainder.transformed_pointwise
