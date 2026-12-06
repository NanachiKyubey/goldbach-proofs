import Goldbach.DoubleSieve7MajorantStrata
import Goldbach.DoubleSieve7SpectralEstimateAverages

namespace Goldbach.DS7

open MeasureTheory

noncomputable section

/-- Restoring the lift count and Poisson prefactor to the modulus budget
uses the product of the three divided side lengths. -/
theorem poisson_lift_normalization_le {X g V : ℕ} {A B F H D : ℝ}
    (hV : 0 < V) (hg : g ≤ V) (hH : 0 < H)
    (hprod₀ : 0 ≤ A * B * F) (hprod : A * B * F ≤ D * x X / V) :
    (g : ℝ) * (A * B / H) ^ 2 * (H ^ 2 * F ^ 2) ≤ (D * x X) ^ 2 := by
  have hV₀ : 0 < (V : ℝ) := Nat.cast_pos.mpr hV
  have hg₂ : (g : ℝ) ≤ (V : ℝ) ^ 2 :=
    (Nat.cast_le.mpr hg).trans (le_self_pow₀ (Nat.one_le_cast.mpr hV) (by decide))
  calc
    _ = (g : ℝ) * (A * B * F) ^ 2 := by field_simp
    _ ≤ (g : ℝ) * (D * x X / V) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprod₀ hprod 2) (Nat.cast_nonneg _)
    _ ≤ (V : ℝ) ^ 2 * (D * x X / V) ^ 2 := mul_le_mul_of_nonneg_right hg₂ (sq_nonneg _)
    _ = _ := by field_simp

/-- A uniform fixed-dyad estimate on the common offset interval restores
the total normalization to (X^{1+r}) times the supplied spectral or
elementary loss. -/
theorem integrate_commonOffset_poisson_le {X g V : ℕ} {A B F H D L r : ℝ}
    (hX : 0 < x X) (hV : 0 < V) (hg : g ≤ V) (hH : 0 < H)
    (hprod₀ : 0 ≤ A * B * F) (hprod : A * B * F ≤ D * x X / V)
    (hL : 0 ≤ L) (G : ℝ → ℝ) (hG : IntegrableOn G (commonOffset X r))
    (hbound : ∀ β ∈ commonOffset X r,
      G β ≤ (g : ℝ) * (A * B / H) ^ 2 * (H ^ 2 * F ^ 2) * L) :
    (∫ β in commonOffset X r, G β) ≤ 4 * D ^ 2 * x X ^ (1 + r) * L := by
  let U : ℝ := (D * x X) ^ 2 * L
  let W : ℝ := 2 * x X ^ (-1 + r)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hU (β : ℝ) (hβ : β ∈ commonOffset X r) : G β ≤ U :=
    (hbound β hβ).trans (mul_le_mul_of_nonneg_right (poisson_lift_normalization_le hV hg hH hprod₀ hprod) hL)
  have hv : (volume : Measure ℝ).real (commonOffset X r) = 4 * x X ^ (-1 + r) := by
    change (volume : Measure ℝ).real (Set.Icc (-W) W) = _
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hW])]
    dsimp [W]
    ring
  calc
    _ ≤ ∫ _β in commonOffset X r, U :=
      setIntegral_mono_on hG continuous_const.integrableOn_Icc measurableSet_Icc hU
    _ = 4 * x X ^ (-1 + r) * ((D * x X) ^ 2 * L) := by rw [setIntegral_const, hv, smul_eq_mul]
    _ = 4 * D ^ 2 * (x X ^ (-1 + r) * x X ^ (2 : ℝ)) * L := by rw [Real.rpow_two]; ring
    _ = _ := by
      rw [← Real.rpow_add hX, show -1 + r + 2 = 1 + r by ring]

/-- The strict quarter cap gives a fixed power saving on the nonzero
spectral term once the shell exponent is at most half the short slack. -/
theorem shortModulusRatio_saving {X : ℕ} {H F σ r : ℝ} (hX : 1 ≤ x X) (hF : 0 < F)
    (hH : x X ^ (1 / 2 - 2 * r) / 2 ≤ H) (hshort : F ≤ x X ^ (1 / 4 - σ))
    (hr : r ≤ σ / 2) :
    (H / F ^ 2) ^ (-(1 / 2) : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * x X ^ (-(1 / 2) * σ) := by
  have hx := zero_lt_one.trans_le hX
  calc
    _ ≤ (x X ^ (2 * σ - 2 * r) / 2) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (shortModulusRatio_lower hx hF hH hshort) (by norm_num)
    _ = (2 : ℝ) ^ (1 / 2 : ℝ) * x X ^ ((2 * σ - 2 * r) * (-(1 / 2))) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx.le,
        Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)

end

end Goldbach.DS7
