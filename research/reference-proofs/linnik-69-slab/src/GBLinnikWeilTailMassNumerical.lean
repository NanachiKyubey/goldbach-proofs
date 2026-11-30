import GBLinnikWeilGrid
import GBLinnikWeilTrigWideCertificate
import GBLinnikWeilAtanCertificate
import GBLinnikWeilActualArchimedean
open Finset Set MeasureTheory
namespace GBLinnikWeilTailMassNumerical
open GBLinnikWeilAtanCertificate GBLinnikMinorWeilCos GBLinnikWeilGrid

def V : ℚ := 9/2
def step : ℚ := (471/50)/80
def endpoint (i : ℕ) : ℚ := i*step
def s (i : ℕ) : ℚ := endpoint i / V
def cosMin (r : ℚ) : ℚ :=
  max 0 (max (GBLinnikWeilTrigWideCertificate.qSum (r/2) 0 14)
                (-(GBLinnikWeilTrigWideCertificate.qSum (r/2) 0 15)))
def dMax (r : ℚ) : ℚ := max (piHi^2-r^2) (r^2-piLo^2)
def wMin (r : ℚ) : ℚ := 8*piLo^2*V*(cosMin r)^2/(dMax r)^2

theorem piL : (piLo:ℝ) ≤ Real.pi := by simpa [piLo] using Real.pi_gt_d20.le
theorem piH : Real.pi ≤ (piHi:ℝ) := by simpa [piHi] using Real.pi_lt_d20.le

theorem cosMin_spec {r : ℚ} (hr : 0 ≤ r) (hr' : r ≤ 10) :
    (cosMin r:ℝ) ≤ |Real.cos ((r:ℝ)/2)| := by
  have hh := GBLinnikWeilTrigWideCertificate.cos_bounds (x:=r/2)
    (by positivity) (by linarith) 6
  rw [Rat.cast_div,Rat.cast_ofNat] at hh
  unfold cosMin
  rw [Rat.cast_max,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (hh.1.trans (le_abs_self _))
    ((neg_le_neg hh.2).trans (neg_le_abs _)))

theorem angle_excludes_poles {r : ℚ} (hr : 0 ≤ r)
    (h : r < piLo ∨ piHi < r) : (r:ℝ) ≠ Real.pi ∧ (r:ℝ) ≠ -Real.pi := by
  have hrR : 0 ≤ (r:ℝ) := by exact_mod_cast hr
  constructor
  · rcases h with h|h
    · exact ((Rat.cast_lt (K := ℝ)).mpr h).trans_le piL |>.ne
    · exact (piH.trans_lt ((Rat.cast_lt (K := ℝ)).mpr h)).ne'
  · exact ne_of_gt (by linarith [Real.pi_pos])

theorem wMin_spec {r : ℚ} (hr : 0 ≤ r) (hr' : r ≤ 10)
    (hex : r < piLo ∨ piHi < r) :
    (wMin r:ℝ) ≤ weilHatWidth (V:ℝ) ((r:ℝ)/(V:ℝ)) := by
  have hv : 0 < (V:ℝ) := by norm_num [V]
  obtain ⟨h1,h2⟩ := angle_excludes_poles hr hex
  have he : (V:ℝ)*((r:ℝ)/(V:ℝ)) = (r:ℝ) := by field_simp
  rw [weilHatWidth_formula _ _ (by rwa [he]) (by rwa [he]),he]
  have hPL : 0 ≤ (piLo:ℝ) := by norm_num [piLo]
  have h1' := pow_le_pow_left₀ hPL piL 2
  have h2' := pow_le_pow_left₀ Real.pi_pos.le piH 2
  have hden : |Real.pi^2-(r:ℝ)^2| ≤ (dMax r:ℝ) := by
    unfold dMax
    push_cast
    apply abs_le.mpr
    have hL := le_max_right ((piHi:ℝ)^2-(r:ℝ)^2) ((r:ℝ)^2-(piLo:ℝ)^2)
    have hH := le_max_left ((piHi:ℝ)^2-(r:ℝ)^2) ((r:ℝ)^2-(piLo:ℝ)^2)
    constructor <;> linarith only [h1',h2',hL,hH]
  have hdenSq : (Real.pi^2-(r:ℝ)^2)^2 ≤ (dMax r:ℝ)^2 := by
    rw [← sq_abs (Real.pi^2-(r:ℝ)^2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hden 2
  have hp : 0 < (Real.pi^2-(r:ℝ)^2)^2 := by
    have hn : Real.pi^2-(r:ℝ)^2 ≠ 0 := by
      rw [show Real.pi^2-(r:ℝ)^2=(Real.pi-(r:ℝ))*(Real.pi+(r:ℝ)) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr h1.symm) (by intro h; apply h2; linarith)
    exact sq_pos_of_ne_zero hn
  have hmin₀ : 0 ≤ (cosMin r:ℝ) := by
    have hh : 0 ≤ cosMin r := le_max_left .. 
    exact_mod_cast hh
  have hc := pow_le_pow_left₀ hmin₀ (cosMin_spec hr hr') 2
  rw [sq_abs] at hc
  unfold wMin
  push_cast
  exact (div_le_div_of_nonneg_left (by positivity) hp hdenSq).trans
    (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by norm_num)) hv.le)
        hc (by positivity) (by positivity)) hp.le)

def safeEnd (i : ℕ) : Prop :=
  let r := endpoint (i+1)
  0 ≤ r ∧ r ≤ 10 ∧ (r < piLo ∨ piHi < r)
instance (i : ℕ) : Decidable (safeEnd i) := by unfold safeEnd; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoints_checked : ∀ i ∈ range 80, safeEnd i := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem lower_sum_checked :
    (978/1000:ℚ)*piHi*(1001/1000) ≤
      ∑ i ∈ range 80, (step/V)*wMin (endpoint (i+1)) := by decide +kernel

theorem s_mono : Monotone (fun i => (s i:ℝ)) := by
  intro i j hij
  unfold s endpoint
  push_cast
  gcongr <;> norm_num [step,V]

theorem nonneg_hat (t : ℝ) : 0 ≤ weilHatWidth (V:ℝ) t :=
  GBLinnikWeilActualArchimedean.hatWidth_nonneg _ _ (by norm_num [V])

theorem integ_hat : Integrable (weilHatWidth (V:ℝ)) := by
  have h := (GBLinnikWeilActualArchimedean.eta_integrable (V:ℝ) 0 (by norm_num [V])).const_mul (2*Real.pi)
  convert h using 1
  funext t
  unfold GBLinnikWeilActualArchimedean.η
  rw [sub_zero]
  field_simp

theorem basic_weighted_tail_mass {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) (3*Real.pi/(V:ℝ)), 1 ≤ f t)
    (hI : IntervalIntegrable (fun t => weilHatWidth (V:ℝ) t * f t) volume 0 (3*Real.pi/(V:ℝ))) :
    (978/1000:ℝ) ≤
      (∫ t in (0:ℝ)..(3*Real.pi/(V:ℝ)), weilHatWidth (V:ℝ) t * f t)/(Real.pi*(1001/1000)) := by
  have hv : 0 < (V:ℝ) := by norm_num [V]
  have hs0 : (s 0:ℝ) = 0 := by norm_num [s,endpoint]
  have hu : (s 80:ℝ) ≤ 3*Real.pi/(V:ℝ) := by
    apply (le_div_iff₀ hv).2
    have h : 3*(piLo:ℝ) ≤ 3*Real.pi := by linarith only [piL]
    norm_num [s,endpoint,step,V,piLo] at h ⊢
    linarith only [h]
  have H : (∑ i ∈ range 80, ((s (i+1):ℝ)-(s i:ℝ))*(wMin (endpoint (i+1)):ℝ)) ≤
        ∫ t in (s 0:ℝ)..(s 80:ℝ), weilHatWidth (V:ℝ) t := by
    apply lower_grid s_mono (fun i _ => integ_hat.intervalIntegrable)
    intro i hi t ht
    obtain ⟨hr,hr',hex⟩ := endpoints_checked i (mem_range.mpr hi)
    have hW := wMin_spec hr hr' hex
    have hzero (j : ℕ) : 0 ≤ (s j:ℝ) := by
      have h : (s 0:ℝ) ≤ (s j:ℝ) := s_mono (Nat.zero_le j)
      rwa [hs0] at h
    have hend : (s (i+1):ℝ) ∈ Icc (0:ℝ) (3*Real.pi/(V:ℝ)) := by
      exact ⟨hzero _, (s_mono (by omega : i+1≤80)).trans hu⟩
    have ht' : t ∈ Icc (0:ℝ) (3*Real.pi/(V:ℝ)) :=
      ⟨(hzero i).trans ht.1, ht.2.trans hend.2⟩
    have hW' : (wMin (endpoint (i+1)):ℝ) ≤ weilHatWidth (V:ℝ) (s (i+1):ℝ) := by
      simpa [s] using hW
    exact hW'.trans (weilHatWidth_first_lobe _ hv ht' hend ht.2)
  rw [hs0] at H
  have H' := H.trans (lower_prefix hu (integ_hat.intervalIntegrable) (integ_hat.intervalIntegrable)
    (fun t _ => nonneg_hat t))
  have hR : (978/1000:ℝ)*(piHi:ℝ)*(1001/1000) ≤
      ∑ i ∈ range 80, ((step/V:ℚ):ℝ)*(wMin (endpoint (i+1)):ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr lower_sum_checked
    push_cast at hh ⊢
    exact hh
  have hw (i : ℕ) : (s (i+1):ℝ)-(s i:ℝ) = ((step/V:ℚ):ℝ) := by
    unfold s endpoint
    push_cast
    ring
  simp_rw [hw] at H'
  have H'' := hR.trans H'
  have hweight := intervalIntegral.integral_mono_on
    (show (0:ℝ) ≤ 3*Real.pi/(V:ℝ) by positivity) integ_hat.intervalIntegrable hI
    (fun t ht => le_mul_of_one_le_right (nonneg_hat t) (hf t ht))
  apply (le_div_iff₀ (by positivity)).2
  have hπ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left piH (show 0 ≤ (978/1000:ℝ) by norm_num))
    (show 0 ≤ (1001/1000:ℝ) by norm_num)
  linarith only [hπ,H'',hweight]

theorem cosh_tail_mass (δ : ℝ) :
    (978/1000:ℝ) ≤
      (∫ t in (0:ℝ)..(3*Real.pi/(V:ℝ)), weilHatWidth (V:ℝ) t * Real.cosh (δ*t)) /
        (Real.pi*(1001/1000)) := by
  apply basic_weighted_tail_mass
  · intro t _
    rw [Real.cosh_eq,Real.exp_neg]
    let q := Real.exp (δ*t)
    change 1 ≤ (q+q⁻¹)/2
    have hq : 0 < q := Real.exp_pos _
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    have hh : 2*q ≤ q*q + 1 := by nlinarith [sq_nonneg (q-1)]
    have hg : (2:ℝ) ≤ (q*q+1)/q := (le_div_iff₀ hq).2 hh
    have he : (q*q+1)/q = q+q⁻¹ := by field_simp
    rw [he] at hg
    simpa using hg
  · exact integ_hat.intervalIntegrable.mul_continuousOn
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn

#print axioms cosh_tail_mass
#print axioms basic_weighted_tail_mass
end GBLinnikWeilTailMassNumerical
