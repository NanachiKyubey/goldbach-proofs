import GBLinnikMGlobSlab
import GBLinnikMajorAnalyticCompactRamanujan

open Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z)
open GBLinnikMajorAnalyticCompactGauss

/-- The physical pole exactly equals the primitive principal Gamma kernel with
its original Gauss coefficient. The angle convention is w=-2πYβ. -/
theorem pole_eq_gauss_K {q a : ℕ} [NeZero q] (ha : a.Coprime q) (Y β : ℝ) :
    pole q Y β =
      (gauss (phase q a) (1 : DirichletCharacter ℂ q) / (q.totient:ℂ)) *
        K (Z Y⁻¹ (-(2*π*Y*β))) 1 := by
  rw [GBLinnikMajorAnalyticCompactRamanujan.principal_gauss q a ha]
  unfold pole K
  rw [Complex.cpow_neg_one, Complex.Gamma_one, mul_one]
  congr 1
  unfold Z poleArg
  push_cast
  rw [neg_mul, ← sub_eq_add_neg, mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]

lemma global_cutoff_le_dirichlet {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    4*Qglob N ≤ QD (Yof N) := by
  let Y := Yof N
  have hY : 0<Y := (by norm_num : (0:ℝ)<10^22).trans_le
    (GBLinnikCentralPrincipalGamma.physical_threshold hN)
  have hSQ : √(√Y) = Y^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow (√Y), Real.sqrt_eq_rpow Y, ←Real.rpow_mul hY.le]
    norm_num
  have hroot : 310000≤Y^(1/4:ℝ) := by
    rw [←hSQ]
    exact GBLinnikQuarterArcScalar.frozen_quarter_floor hN
  have hc : (6/5:ℝ)^(1/4:ℝ) ≤ 2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤6/5)
      (by norm_num : (1/4:ℝ)≤1)).trans (by rw [Real.rpow_one]; norm_num)
  have hs : (Y^(1/4:ℝ))^2=√Y := by
    rw [←hSQ,Real.sq_sqrt (Real.sqrt_nonneg Y)]
  rw [Qglob_scale hY]
  unfold QD
  change 4*(25*(6/5:ℝ)^(1/4:ℝ)*Y^(1/4:ℝ)) ≤ cD*√Y
  rw [←hs]
  unfold cD
  have hfinal : 4*(25*(6/5:ℝ)^(1/4:ℝ)) ≤ (23/10:ℝ)*Y^(1/4:ℝ) :=
    by linarith only [hroot,hc]
  simpa only [pow_two,mul_assoc] using
    mul_le_mul_of_nonneg_right hfinal (show 0≤Y^(1/4:ℝ) by positivity)

theorem widths_nested {N q : ℕ} [NeZero q] (hN : (2^13-2)*2^61+4*10^18<N) :
    (1:ℝ)/((q:ℝ)*QD (Yof N)) ≤ 1/(4*(q:ℝ)*Qglob N) := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hY : 0<Yof N := (by norm_num : (0:ℝ)<10^22).trans_le
    (GBLinnikCentralPrincipalGamma.physical_threshold hN)
  have hG : 0 < Qglob N := by rw [Qglob_scale hY]; positivity
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (4:ℝ)*(q:ℝ)*Qglob N=(q:ℝ)*(4*Qglob N) by ring]
  exact
    mul_le_mul_of_nonneg_left (global_cutoff_le_dirichlet hN) hqR.le

#print axioms pole_eq_gauss_K
#print axioms widths_nested
end GBLinnikMGlobPointwise
