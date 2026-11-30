import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real
noncomputable section
namespace GBLinnikMinorGaussScale

/-- The √q Gauss loss is paid by the √(u·cD) in the certified Weil
normalization, leaving exactly Y^(3/4) log Y. -/
theorem scale {q u Y K M B : ℝ} (hY : 1<Y) (hu : 0<u) (hq : 0≤q)
    (hqY : q ≤ u*√Y) (hM : 0≤M) (hB : 0≤B)
    (hG : √(2*Y⁻¹/π)*M ≤ √q*B)
    (hZ : (√u*√(2*π)/(2*Real.log Y))*B ≤ K) :
    M ≤ K*Y^(3/4:ℝ)*Real.log Y := by
  have hY₀ : 0<Y := by linarith
  have hLog : 0<Real.log Y := Real.log_pos hY
  have h₀ : 0<√(2*Y⁻¹/π) := by positivity
  have hR : √q ≤ √u * √(√Y) := by
    rw [← Real.sqrt_mul hu.le]
    exact Real.sqrt_le_sqrt hqY
  have hh := hG.trans (mul_le_mul_of_nonneg_right hR hB)
  have hc : √(2*Y⁻¹/π)*√Y*(√(2*π)/2) = 1 := by
    apply (sq_eq_sq₀ (by positivity) (by norm_num)).1
    rw [mul_pow,mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt hY₀.le,
      sq_sqrt (by positivity)]
    field_simp [hY₀.ne',Real.pi_ne_zero]
  have hp : √Y*√(√Y)=Y^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hY₀.le, ← Real.rpow_add hY₀]
    congr 1 <;> norm_num
  have hs : √u*(√(2*π)/2)*B ≤ K*Real.log Y := by
    rw [div_mul_eq_mul_div] at hZ
    have h := (div_le_iff₀ (show 0<2*Real.log Y by positivity)).mp hZ
    linarith only [h]
  have hA := mul_le_mul_of_nonneg_right hh
    (show 0≤√Y*(√(2*π)/2) by positivity)
  have hA' : M ≤ Y^(3/4:ℝ)*(√u*(√(2*π)/2)*B) := by
    calc
      M = (√(2*Y⁻¹/π)*M)*(√Y*(√(2*π)/2)) := by linear_combination -M*hc
      _ ≤ _ := hA.trans_eq (by rw [← hp]; ring)
  exact hA'.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))

#print axioms scale
end GBLinnikMinorGaussScale
