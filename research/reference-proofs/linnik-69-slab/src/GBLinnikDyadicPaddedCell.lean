import GBLinnikDyadicPaddedCaps
import GBLinnikDyadicPaddedSum
import GBLinnikMajorAnalyticCompactFirstCharge

open Real Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicPaddedCell
open GBLinnikDyadicPaddedCaps
open GBLinnikDyadicVertical (width)
open GBLinnikDyadicCompact (reduced)
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticCompactCorrections (centeredPrime)
open GBLinnikMajorAnalyticCompactFullQ (arcNorm)
open GBLinnikMajorAnalyticCompletedZeros (rightNonvanishing)
open GBLinnikMajorAnalyticCompactFirstCharge (log_bound_pow_two)

theorem analytic_cell (a : Cap) (ha : capCheck a) {N : ℕ} (hN : 0<N)
    (hhi : N≤a.hi) (hGRH : rightNonvanishing) :
    √(∑ k ∈ range (count a.L), (arcNorm (reduced k) (width k (width0 a.L)) (centeredPrime N))^2)
      ≤ (a.A:ℝ)+a.V+a.C := by
  rcases ha with ⟨_,_,hq,hn,hsy,hY,_,_,hA0,hA,hV0,hV,hC0,hC,_,_,_⟩
  have hd : 0≤(width0 a.L:ℝ) := by
    unfold width0
    split <;> norm_num
  have hYcap : (paramN N)⁻¹ ≤ (Y a:ℝ) := by
    unfold paramN Y
    push_cast
    rw [inv_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by norm_num)
  have hY0 : 0≤(paramN N)⁻¹ := by unfold paramN; positivity
  have hX : 2*π*(paramN N)⁻¹*(width0 a.L:ℝ)≤(X a:ℝ) := by
    unfold X
    push_cast
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by norm_num)) hYcap hY0
        (by norm_num : 0≤2*(3.141593:ℝ))) hd
  have hQ : (X a:ℝ)+((2:ℝ)^(count a.L-1))*84≤2^a.qlog := by exact_mod_cast hq
  have hQ0 : 0<(X a:ℝ)+((2:ℝ)^(count a.L-1))*84 := by
    have h0 := (show 0≤2*π*(paramN N)⁻¹*(width0 a.L:ℝ) by positivity).trans hX
    positivity
  have hD : Real.log ((X a:ℝ)+((2:ℝ)^(count a.L-1))*84)+2≤(D a:ℝ) := by
    have hh := log_bound_pow_two hQ0 a.qlog hQ
    unfold D
    push_cast
    linarith
  have hY' : (Y a:ℝ)≤(a.sy:ℝ)^2 := by exact_mod_cast hY
  have hSY0 : 0≤(a.sy:ℝ) := by exact_mod_cast hsy
  have hSY : √((paramN N)⁻¹)≤(a.sy:ℝ) := Real.sqrt_le_iff.mpr ⟨hSY0,hYcap.trans hY'⟩
  have hLN : Real.log (N:ℝ)≤(lnN a:ℝ) := by
    have hn' : (a.hi:ℝ) ≤ 2^a.nlog := by exact_mod_cast hn
    have hh := log_bound_pow_two (show (0:ℝ)<N by exact_mod_cast hN) a.nlog
      ((show (N:ℝ)≤a.hi by exact_mod_cast hhi).trans hn')
    unfold lnN
    push_cast
    exact hh
  have hb := GBLinnikDyadicPaddedSum.padded_sum_bound N (count a.L) hN hGRH hd hX hD hSY hLN
  have hAb : √(GBLinnikDyadicPaddedSum.A (X a:ℝ) (D a:ℝ) (count a.L)) ≤ (a.A:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by exact_mod_cast hA0,?_⟩
    unfold GBLinnikDyadicPaddedSum.A
    have hh : (body2 a:ℝ)≤(a.A:ℝ)^2 := by exact_mod_cast hA
    unfold body2 at hh
    push_cast at hh
    exact hh
  have hVb : √(GBLinnikDyadicPaddedSum.V (X a:ℝ) (D a:ℝ) (a.sy:ℝ) (width0 a.L:ℝ) (count a.L)) ≤ (a.V:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by exact_mod_cast hV0,?_⟩
    unfold GBLinnikDyadicPaddedSum.V
    have hh : (vertical2 a:ℝ)≤(a.V:ℝ)^2 := by exact_mod_cast hV
    unfold vertical2 at hh
    push_cast at hh
    exact hh
  have hCb : √(GBLinnikDyadicPaddedSum.C (lnN a:ℝ) (width0 a.L:ℝ) (count a.L)) ≤ (a.C:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by exact_mod_cast hC0,?_⟩
    unfold GBLinnikDyadicPaddedSum.C
    norm_cast
  exact hb.trans (add_le_add (add_le_add hAb hVb) hCb)

#print axioms analytic_cell
end GBLinnikDyadicPaddedCell
