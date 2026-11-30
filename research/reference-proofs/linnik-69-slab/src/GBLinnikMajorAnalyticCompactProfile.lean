import GBLinnikMajorAnalyticCompactSlice
import GBLinnikLaplaceTailGrowth

open MeasureTheory Set
namespace GBLinnikMajorAnalyticCompactProfile
open GBLinnikMajorAnalyticPoissonActual
open GBLinnikMajorAnalyticCompactSlice
open GBLinnikLaplaceTail

noncomputable section
open Classical

def tailSet : Set ℝ := {v | 16 < |v|}
def shiftRate : ℝ := 2*Real.pi/(6/5)
def ell (U v : ℝ) : ℝ := if v∈tailSet then U+shiftRate*|v| else U
def extra (U v : ℝ) : ℝ :=
  (5/3)*(shiftRate*|v|/U)^(1/2:ℝ)+(2/3)*(shiftRate*|v|/U)^(3/4:ℝ)
def profile (U v : ℝ) : ℝ := 1+tailSet.indicator (extra U) v

lemma tail_meas : MeasurableSet tailSet := measurableSet_lt measurable_const continuous_abs.measurable
lemma shiftRate_pos : 0<shiftRate := by unfold shiftRate; positivity
lemma profile_pos {U : ℝ} (hU : 0≤U) (v : ℝ) : 0<profile U v := by
  unfold profile
  rw [indicator_apply]
  split_ifs <;> try norm_num
  unfold extra
  have hh : 0≤shiftRate*|v|/U := div_nonneg (mul_nonneg shiftRate_pos.le (abs_nonneg v)) hU
  positivity

lemma profile_meas (U : ℝ) : Measurable (profile U) := by
  unfold profile
  exact measurable_const.add ((by unfold extra; fun_prop : Measurable (extra U)).indicator tail_meas)

lemma ell_ge (U v : ℝ) : U≤ell U v := by
  unfold ell
  split_ifs <;> first | exact le_rfl | linarith [mul_nonneg shiftRate_pos.le (abs_nonneg v)]

lemma ell_covers {U V v : ℝ} (h : V+16*shiftRate ≤ U) :
    V+shiftRate*|v| ≤ ell U v := by
  unfold ell
  split_ifs with hv
  · have h0 := shiftRate_pos
    linarith
  · have hv' : |v|≤16 := le_of_not_gt hv
    have hh := mul_le_mul_of_nonneg_left hv' shiftRate_pos.le
    linarith

/-- Certified shift profile: it reuses the full head-and-tail spectral
constant C=17; logarithmic and length growth is entirely in profile. -/
theorem energy_growth {q : ℕ} [NeZero q] {U : ℝ} (hU : 60≤U) (v : ℝ) :
    energyScale q (ell U v) ≤ energyScale q U*(profile U v)^2 := by
  unfold ell profile
  rw [indicator_apply]
  by_cases hv : v∈tailSet
  · simp only [hv,if_true]
    let x := shiftRate*|v|/U
    have hX : 0≤x := by unfold x; positivity [shiftRate_pos]
    have hP : 0<U := by linarith
    have hQ : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
    have hEq : U+shiftRate*|v|=U*(1+x) := by unfold x; field_simp
    have he : D q (U+shiftRate*|v|) 0 = D q U 0+Real.log (1+x) := by
      unfold D
      rw [hEq,← mul_assoc,Real.log_mul (by positivity) (by positivity)]
      ring
    have hD : 6≤D q U 0 := six_le_D (q:=q) hU (by norm_num)
    have hDL : 0≤D q U 0+Real.log (1+x) := by
      have h := Real.log_nonneg (show 1≤1+x by linarith)
      linarith
    have hL := Real.log_nonneg (show 1≤1+x by linarith)
    have hs : Real.sqrt (1+x)*(D q U 0+Real.log (1+x)) ≤ D q U 0*(1+extra U v) := by
      calc
        _ ≤ Real.sqrt (1+x)*(D q U 0*(1+Real.log (1+x)/6)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          nlinarith only [mul_nonneg (show 0≤D q U 0-6 by linarith) hL]
        _ = D q U 0*(Real.sqrt (1+x)*(1+Real.log (1+x)/6)) := by ring
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left (sqrt_log_le x hX) (show 0≤D q U 0 by linarith) using 1
          unfold extra x
          ring
    have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hDL) hs 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hh
    unfold energyScale
    rw [he,hEq]
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤17*U by positivity)
    convert hh' using 1 <;> ring
  · simp [hv]

private lemma tail_moment_integrable (r : ℝ) (hr : r<2) :
    IntegrableOn (fun v : ℝ => |v|^r*‖kernel (6/5) v‖) tailSet := by
  have hI := ((tail_pow_integrable 16 r (by norm_num) hr).1).const_mul (coeff (6/5))
  apply hI.mono'
    (((continuous_abs.measurable.pow_const r).mul ((kernel_continuous (6/5) (by norm_num)).measurable.norm)).aestronglyMeasurable)
  apply ae_restrict_of_forall_mem tail_meas
  intro v hv
  have h : (16:ℝ) < |v| := hv
  change ‖|v|^r*‖kernel (6/5) v‖‖ ≤ coeff (6/5)*|v|^(r-3)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg v) r) (norm_nonneg _))]
  exact moment_pointwise (6/5) v r h.le

/-- The true weighted kernel mass is at most 2.088 using the independently
proved full 2.081 kernel mass and the exact two tail moments. -/
theorem weighted_mass {U : ℝ} (hU : 60≤U)
    (hK : (∫ v : ℝ, ‖kernel (6/5) v‖)≤2.081) :
    Integrable (fun v : ℝ => ‖kernel (6/5) v‖*profile U v) ∧
      (∫ v : ℝ, ‖kernel (6/5) v‖*profile U v)≤2.088 := by
  have hU0 : 0<U := by linarith
  let x := shiftRate/U
  let A := (5/3:ℝ)*x^(1/2:ℝ)
  let C := (2/3:ℝ)*x^(3/4:ℝ)
  let S := fun r : ℝ => tailSet.indicator (fun v : ℝ => |v|^r*‖kernel (6/5) v‖)
  have hX : 0≤x := by unfold x; positivity [shiftRate_pos]
  have hF (v : ℝ) : ‖kernel (6/5) v‖*profile U v =
      ‖kernel (6/5) v‖+A*S (1/2) v+C*S (3/4) v := by
    have hW : shiftRate*|v|/U=x*|v| := by unfold x; ring
    unfold profile S
    simp only [indicator_apply]
    by_cases hv : v∈tailSet
    · simp only [hv,if_true,extra,hW,Real.mul_rpow hX (abs_nonneg v),A,C]
      ring
    · simp [hv]
  have hS (r : ℝ) (hr : r<2) : Integrable (S r) := by
    unfold S
    rw [integrable_indicator_iff tail_meas]
    exact tail_moment_integrable r hr
  have hNorm := (kernel_integrable (6/5) (by norm_num)).norm
  have hI := (hNorm.add ((hS (1/2) (by norm_num)).const_mul A)).add
    ((hS (3/4) (by norm_num)).const_mul C)
  simp_rw [hF]
  change Integrable _ _ ∧ _ ≤ _
  refine ⟨hI,?_⟩
  have hE : (∫ v, ‖kernel (6 / 5) v‖ + A * S (1 / 2) v + C * S (3 / 4) v) =
      (∫ v, ‖kernel (6 / 5) v‖) + A*(∫ v, S (1/2) v) + C*(∫ v, S (3/4) v) := by
    calc
      _ = (∫ v, ‖kernel (6/5) v‖ + A*S (1/2) v) + (∫ v, C*S (3/4) v) :=
        integral_add (hNorm.add ((hS (1/2) (by norm_num)).const_mul A)) ((hS (3/4) (by norm_num)).const_mul C)
      _ = _ := by rw [integral_add hNorm ((hS (1/2) (by norm_num)).const_mul A),integral_const_mul,integral_const_mul]
  rw [hE]
  have hX' : x≤(9/100:ℝ) := by
    unfold x shiftRate
    rw [div_le_iff₀ hU0]
    linarith [Real.pi_lt_d2]
  have h1 : x^(1/2:ℝ)≤(3/10:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hX'⟩
  have h2 : x^(3/4:ℝ)≤(18/100:ℝ) := by
    have h0 := Real.rpow_le_rpow hX hX' (show 0≤(3/4:ℝ) by norm_num)
    have h1' : (9/100:ℝ)^(3/4:ℝ)≤18/100 := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ)≤18/100) (by decide : (4:ℕ)≠0)).mp
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤9/100)]
      norm_num [Real.rpow_ofNat]
    exact h0.trans h1'
  have ho (r : ℝ) :
      (∫ v, S r v) = ∫ v in tailSet, |v|^r*‖kernel (6/5) v‖ := by
    unfold S
    rw [integral_indicator tail_meas]
  rw [ho,ho]
  have hHalf := mul_le_mul_of_nonneg_left moment_half (show 0≤A by unfold A; positivity)
  have hThree := mul_le_mul_of_nonneg_left moment_threequarters (show 0≤C by unfold C; positivity)
  unfold A C at *
  unfold tailSet at *
  linarith only [hK,hHalf,hThree,h1,h2]

theorem spectral_constant_comparison :
    (17:ℝ)*2.088^2 ≤ 19.8664*2.0069^2 := by norm_num

end
end GBLinnikMajorAnalyticCompactProfile
#print axioms GBLinnikMajorAnalyticCompactProfile.energy_growth
#print axioms GBLinnikMajorAnalyticCompactProfile.weighted_mass
