import GBLinnikEnergyDiagonalModel
import GBLinnikEnergyDiagonalArithmetic
import GBLinnikWeightedDiagonalPNT

open Finset Real
noncomputable section
namespace GBLinnikEnergyDiagonalCharge
open GBLinnikEnergySubtract GBLinnikEnergyDiagonalModel GBLinnikEnergyDiagonalArithmetic
open GBLinnikWeightedCorrelation GBLinnikWeightedDiagonalPNT
open GBLinnikMajorAnalyticCompletedZeros

theorem diagonal_le {N Q : ℕ} (hG : rightNonvanishing) (hN : 10^22≤N) :
    corr N 0/((3/4:ℝ)*N)-signedModel Q 0*osc N 0 ≤
      (Real.log N - Real.log ((Q:ℝ)+1))/2+12*Real.log N/√(N:ℝ) := by
  have hN3 : 2<N := by norm_num at hN; omega
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hS : 0<√(N:ℝ) := Real.sqrt_pos.2 hNp
  have hSq := Real.sq_sqrt hNp.le
  have h1 := corr_diagonal_le hG hN
  have h2 := invPhi_lower Q
  have h3 := div_le_div_of_nonneg_right h1 (by positivity : 0≤(3/4:ℝ)*N)
  have he :
      Real.log N*((3/8:ℝ)*N+9*√(N:ℝ))/((3/4:ℝ)*N) =
        Real.log N/2+12*Real.log N/√(N:ℝ) := by
    rw [←hSq,Real.sqrt_sq_eq_abs,abs_of_nonneg hS.le]
    field_simp
    <;> ring
  rw [he] at h3
  rw [model_diagonal Q,osc_zero hN3,mul_one]
  linarith only [h2,h3]

#print axioms diagonal_le
end GBLinnikEnergyDiagonalCharge
