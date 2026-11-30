import GBLinnikE2FullZeroBudget
import GBLinnikE2GammaPacket
import GBLinnikMajorAnalyticPoissonUniform

open MeasureTheory Real Complex Set
noncomputable section
namespace GBLinnikE2SignedGamma
open GBLinnikE2FullZeroBudget GBLinnikE2GammaPacket GBLinnikE2Tail
open GBLinnikE2ActualCover
open GBLinnikMajorAnalyticCriticalGamma GBLinnikMajorAnalyticAmplitude
open GBLinnikMajorAnalyticWindowFrozen GBLinnikMajorAnalyticLogAngle
open GBLinnikMajorAnalyticPoissonHead GBLinnikMajorAnalyticPoissonHeadEnergy
open GBLinnikMajorAnalyticPoissonActual GBLinnikMajorAnalyticPoissonUniform
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticCompletedZeros

def Z (lam u : ℝ) : ℂ := (lam:ℂ)*(1+(u:ℂ)*Complex.I)
def coef {ι : Type*} (lam : ℝ) (γ : ι → ℝ) (c : ι → ℂ) (i : ι) : ℂ :=
  c i*phase (-γ i) (Real.log lam)
def Packet {ι : Type*} (lam : ℝ) (γ : ι → ℝ) (c : ι → ℂ) (ε v : ℝ) : ℂ :=
  ∑' i, coef lam γ c i * amp ε (γ i) v * phase (-γ i) v
def energy {ι : Type*} (lam : ℝ) (γ : ι → ℝ) (c : ι → ℂ) (u : ℝ) : ℝ :=
  lam*‖∑' i, c i*(Complex.Gamma (rho (γ i))*(Z lam u)^(-rho (γ i)))‖^2

lemma coef_bound {ι : Type*} (lam : ℝ) (γ : ι → ℝ) (c : ι → ℂ) (hc : ∀ i, ‖c i‖≤1) :
    ∀ i, ‖coef lam γ c i‖≤1 := by
  intro i
  simpa only [coef,norm_mul,GBLinnikE2GammaPacket.phase_norm,mul_one] using hc i

lemma exp_B (u : ℝ) : Real.exp (B u) = √(1+u^2) := by
  unfold B
  rw [Real.exp_half,Real.exp_log (by positivity)]

lemma B_nonneg (u : ℝ) : 0 ≤ B u := by
  unfold B
  exact div_nonneg (Real.log_nonneg (by linarith [sq_nonneg u])) (by norm_num)

lemma B_even (u : ℝ) : B (-u)=B u := by simp [B]
lemma B_abs (u : ℝ) : B |u|=B u := by simp [B,sq_abs]

lemma B_monoOn : MonotoneOn B (Ici 0) := by
  intro a ha b hb h
  unfold B
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.log_le_log (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (show 0≤a from ha) h 2) _)

lemma Z_re (lam u : ℝ) : (Z lam u).re = lam := by simp [Z,Complex.mul_re]
lemma Z_im (lam u : ℝ) : (Z lam u).im = lam*u := by simp [Z,Complex.mul_im]
lemma Z_nonzero {lam : ℝ} (h : 0<lam) (u : ℝ) : Z lam u≠0 := by
  intro hz
  have he := congrArg Complex.re hz
  rw [Z_re,Complex.zero_re] at he
  exact h.ne' he

lemma norm_Z {lam : ℝ} (h : 0<lam) (u : ℝ) : ‖Z lam u‖=lam*Real.exp (B u) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,Z_re,Z_im,mul_pow,exp_B,Real.sq_sqrt (by positivity)]
  ring

lemma arccos_Z {lam : ℝ} (h : 0<lam) (u : ℝ) :
    arccos ((Z lam u).re/‖Z lam u‖)=theta (B u) := by
  rw [Z_re,norm_Z h,div_mul_eq_div_div,div_self h.ne',exp_B]
  have he : (√(1+u^2))⁻¹ = (√(1+|u|^2))⁻¹ := by rw [sq_abs]
  rw [one_div,he,← Real.arctan_eq_arccos (abs_nonneg u)]
  rw [show B u = Real.log (√(1+|u|^2)) by
    rw [Real.log_sqrt (by positivity),sq_abs]; rfl]
  exact (theta_eq_arctan (abs_nonneg u)).symm

lemma arg_Z_pos {lam u : ℝ} (h : 0<lam) (hu : 0≤u) :
    (Z lam u).arg=(1:ℝ)*theta (B u) := by
  rw [one_mul,Complex.arg_of_im_nonneg_of_ne_zero
    (by rw [Z_im]; positivity) (Z_nonzero h u),arccos_Z h]

lemma arg_Z_neg {lam u : ℝ} (h : 0<lam) (hu : u≤0) :
    (Z lam u).arg=(-1:ℝ)*theta (B u) := by
  rcases eq_or_lt_of_le hu with rfl | hn
  · rw [arg_Z_pos h le_rfl]
    have h0 : theta (B 0)=0 := by simp [theta,B]
    rw [h0,mul_zero,mul_zero]
  rw [Complex.arg_of_im_neg (by rw [Z_im]; exact mul_neg_of_pos_of_neg h hn),
    arccos_Z h,neg_one_mul]

lemma energy_eq {ι : Type*} (lam : ℝ) (hl : 0<lam) (γ : ι → ℝ) (c : ι → ℂ)
    (ε u : ℝ) (harg : (Z lam u).arg=ε*theta (B u)) :
    energy lam γ c u=Real.exp (-B u)*‖Packet lam γ c ε (B u)‖^2 := by
  unfold energy Packet coef
  rw [packet_norm_sq (Z lam u) (Z_nonzero hl u) ε lam (B u) hl (norm_Z hl u) harg]
  have hh : lam*(lam⁻¹*Real.exp (-B u)) = Real.exp (-B u) := by
    rw [←mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
  rw [←mul_assoc,hh]

lemma energy_continuous_halves {ι : Type*} (lam : ℝ) (hl : 0<lam) (γ : ι → ℝ) (c : ι → ℂ)
    {U : ℝ} (hU : 0≤U)
    (hF : ∀ ε : ℝ, |ε|≤1 → ContinuousOn (Packet lam γ c ε) (Icc 0 (B U))) :
    IntervalIntegrable (energy lam γ c) volume (-U) U := by
  have hMap (u : ℝ) (hu : |u|≤U) : B u ∈ Icc 0 (B U) := by
    refine ⟨B_nonneg _, ?_⟩
    rw [← B_abs u]
    exact B_monoOn (Set.mem_Ici.mpr (abs_nonneg u)) (Set.mem_Ici.mpr hU) hu
  have hcB : Continuous B := by
    unfold B
    fun_prop (disch := intro t; positivity)
  have hExp : Continuous (fun u : ℝ => Real.exp (-B u)) := Real.continuous_exp.comp hcB.neg
  have hCpos : ContinuousOn (energy lam γ c) (Icc 0 U) := by
    have hmap : MapsTo B (Icc 0 U) (Icc 0 (B U)) := fun u hu =>
      hMap u (by rw [abs_of_nonneg hu.1]; exact hu.2)
    have he := hExp.continuousOn.mul (((hF 1 (by norm_num)).comp hcB.continuousOn hmap).norm.pow 2)
    exact he.congr (fun u hu => energy_eq lam hl γ c 1 u (arg_Z_pos hl hu.1))
  have hCneg : ContinuousOn (energy lam γ c) (Icc (-U) 0) := by
    have hmap : MapsTo B (Icc (-U) 0) (Icc 0 (B U)) := fun u hu =>
      hMap u (by rw [abs_of_nonpos hu.2]; linarith [hu.1])
    have he := hExp.continuousOn.mul (((hF (-1) (by norm_num)).comp hcB.continuousOn hmap).norm.pow 2)
    exact he.congr (fun u hu => energy_eq lam hl γ c (-1) u (arg_Z_neg hl hu.2))
  have hi₁ : IntervalIntegrable (energy lam γ c) volume (-U) 0 := (show ContinuousOn (energy lam γ c) (uIcc (-U) 0) by
    rwa [Set.uIcc_of_le (neg_nonpos.mpr hU)]).intervalIntegrable
  have hi₂ : IntervalIntegrable (energy lam γ c) volume 0 U := (show ContinuousOn (energy lam γ c) (uIcc 0 U) by
    rwa [Set.uIcc_of_le hU]).intervalIntegrable
  exact hi₁.trans hi₂

#print axioms energy_eq
#print axioms energy_continuous_halves
end GBLinnikE2SignedGamma
