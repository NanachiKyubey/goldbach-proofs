import GBLinnikAngularFiniteRadii
import GBLinnikMajorAnalyticCompactAngularExceptionalEnvelope
import GBLinnikWeilFastExp
open Real Finset
namespace GBLinnikAngularFiniteRadii
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikWeilFastExp

theorem mass2_cap : mass2 ≤ (0.123:ℝ) := by
  have hq := (bounds_spec (x:=(719:ℚ)/2500) (by norm_num)).2
  have hb : (bounds ((719:ℚ)/2500)).2 ≤ 4/3 := by decide +kernel
  have hb' : ((bounds ((719:ℚ)/2500)).2:ℝ) ≤ 4/3 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hb
  have h : (0.2876:ℝ) ≤ Real.log (4/3) := by
    rw [←Real.log_exp (0.2876:ℝ)]
    apply Real.log_le_log (Real.exp_pos _)
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq ⊢
    exact hq.trans hb'
  unfold mass2
  linarith

theorem mass3_cap : mass3 ≤ (0.00173:ℝ) := by
  have hp : (3.14:ℝ) < π := Real.pi_gt_d2
  have hh : (3.14:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) hp.le 2
  unfold mass3
  norm_num [zpow_neg]
  have hd := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 23/10 by norm_num)
    (show 0<135*(3.14:ℝ)^2 by norm_num) (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤135))
  linarith

theorem mass4_cap : mass4 ≤ (0.000162:ℝ) := by
  have hp : (3.14:ℝ) < π := Real.pi_gt_d2
  have hh : (3.14:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) hp.le 2
  unfold mass4
  norm_num [zpow_neg]
  have hd := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 23/20 by norm_num)
    (show 0<720*(3.14:ℝ)^2 by norm_num) (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤720))
  linarith

def δQ (K : ℕ) : ℚ := 22*(101/800)/(3*((K-2:ℕ):ℚ))

def annQ (d : ℕ) (r s δ : ℚ) : ℚ :=
  (min (1:ℚ) (r+δ))^(12-d) * (min (1:ℚ) (5/4*(s+δ)))^d

def envQ (K d q a : ℕ) : ℚ :=
  let r := rad K q a 0
  let s := rad K q a 1
  let δ := δQ K
  annQ d r s δ + (123/1000)*annQ d r s (2*δ) +
    (173/100000)*annQ d r s (3*δ) + 162/1000000

theorem annularQ_cast (d : ℕ) (r s δ : ℚ) :
    (annQ d r s δ : ℝ) = annularEnvelope d r s δ := by
  unfold annQ annularEnvelope
  push_cast
  rfl

theorem rad_nonneg (K q a c : ℕ) : 0 ≤ rad K q a c := by
  unfold rad
  dsimp only
  positivity

theorem annular_nonneg (d : ℕ) (r s δ : ℝ) (hr : 0≤r) (hs : 0≤s) (hd : 0≤δ) :
    0 ≤ annularEnvelope d r s δ := by
  unfold annularEnvelope
  exact mul_nonneg (pow_nonneg (le_min (by norm_num) (by positivity)) _)
    (pow_nonneg (le_min (by norm_num) (by positivity)) _)

theorem envelope_sound {N K d q a : ℕ} (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hq : 3≤q) (hq' : q≤2000) (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ)) :
    angularMean N K d q a ≤ (envQ K d q a : ℝ) := by
  let r := rad K q a 0
  let s := rad K q a 1
  let δ := δQ K
  have hr : ‖GBLinnikCircle.shiftSpectrum K ((a:ℝ)/q)‖ ≤ (r:ℝ) := by
    simpa [r] using rad_sound (c:=0) hK hq hq'
  have hs : ‖GBLinnikCircle.shiftSpectrum K ((a:ℝ)/q)-1/5‖ ≤ (s:ℝ) := by
    simpa [s,←Complex.ofReal_div] using rad_sound (c:=1) hK hq hq'
  have hπ : 7*π ≤ (22:ℝ) := by linarith [Real.pi_lt_d20]
  have hδ : zoneSlope K (101/800) ≤ (δ:ℝ) := by
    unfold zoneSlope δ δQ
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (by norm_num)) (by positivity)
  have ha := exceptional_angular_envelope hN hK hd (by norm_num : (0:ℝ)≤101/800) hC hr hs hδ
  apply ha.trans
  have hr₀ : 0≤(r:ℝ) := Rat.cast_nonneg.mpr (rad_nonneg ..)
  have hs₀ : 0≤(s:ℝ) := Rat.cast_nonneg.mpr (rad_nonneg ..)
  have hd₀ : 0≤(δ:ℝ) := by unfold δ δQ; push_cast; positivity
  have h₂ := mul_le_mul_of_nonneg_right mass2_cap (annular_nonneg d r s _ hr₀ hs₀
    (mul_nonneg (by norm_num : (0:ℝ)≤2) hd₀))
  have h₃ := mul_le_mul_of_nonneg_right mass3_cap (annular_nonneg d r s _ hr₀ hs₀
    (mul_nonneg (by norm_num : (0:ℝ)≤3) hd₀))
  unfold envQ
  change exceptionalEnvelope d r s δ ≤
    ((annQ d r s δ + (123/1000)*annQ d r s (2*δ) +
    (173/100000)*annQ d r s (3*δ) + 162/1000000:ℚ):ℝ)
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,annularQ_cast]
  unfold exceptionalEnvelope
  linarith [mass4_cap]

end GBLinnikAngularFiniteRadii
#print axioms GBLinnikAngularFiniteRadii.envelope_sound
