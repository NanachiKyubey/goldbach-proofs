import GBLinnikDyadicCompact

open Real Finset
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicPaddedScalar
open GBLinnikMajorAnalyticQuarterCert (pref)
open GBLinnikDyadicParameters (core window pad)
open GBLinnikDyadicVertical (width)

theorem pref_upper : pref ≤ 1.452 := by
  have hP : 2/π≤(0.636621:ℝ) := (div_le_iff₀ Real.pi_pos).2 (by
    linarith [Real.pi_gt_d6])
  have hQ : √(√π)≤(1.33134:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    linarith [Real.pi_lt_d6]
  have hC : (2/π)^(3/4:ℝ)≤(0.712709:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0≤2/π) hP (by norm_num : (0:ℝ)≤3/4)
    apply h.trans
    have h₀ : 0<(0.636621:ℝ) := by norm_num
    have h₁ : 0<(0.712709:ℝ) := by norm_num
    rw [← Real.rpow_le_rpow_iff (by positivity) h₁.le (show (0:ℝ)<4 by norm_num),
      ← Real.rpow_mul h₀.le]
    norm_num
  have hF : 4/(2*π)≤(0.636621:ℝ) := by
    convert hP using 1
    ring
  unfold pref
  calc
    _ ≤ (0.636621:ℝ)*1.33134*(1+0.712709) := by
      gcongr
    _ ≤ _ := by norm_num

theorem pad_upper : pad ≤ 84 := by unfold pad; linarith [Real.pi_lt_d4]

theorem body_factor : (2.088:ℝ)*√17 ≤ 8.61 := by
  rw [mul_comm]
  apply (le_div_iff₀ (show (0:ℝ)<2.088 by norm_num)).mp
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem vertical_factor : (21/2:ℝ)*pref*2.088 ≤ 31.84 := by
  nlinarith only [mul_le_mul_of_nonneg_left pref_upper (show (0:ℝ)≤(21/2)*2.088 by norm_num)]

theorem sum_window_le (Y d : ℝ) (n : ℕ) (hY : 0≤Y) (hd : 0≤d) :
    (∑ k ∈ range n, window Y d k) ≤ 2*(2*π*Y*d) + n*84 := by
  have hw (k : ℕ) : window Y d k = (2*π*Y*d)*(1/2:ℝ)^k + pad := by
    unfold window core width
    ring
  simp_rw [hw, sum_add_distrib,←mul_sum]
  simp only [sum_const,card_range,nsmul_eq_mul]
  rw [mul_comm (2:ℝ) (2*π*Y*d)]
  exact add_le_add (mul_le_mul_of_nonneg_left (GBLinnikDyadicVertical.geometric_le_two n)
    (show 0≤2*π*Y*d by positivity)) (mul_le_mul_of_nonneg_left pad_upper (by positivity))

theorem sum_q_window_le (Y d : ℝ) (n : ℕ) :
    (∑ k ∈ range n, (2:ℝ)^k*window Y d k) ≤ n*(2*π*Y*d)+((2:ℝ)^n-1)*84 := by
  rw [GBLinnikDyadicParameters.padded_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left pad_upper (by
    have h := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=n); linarith))

theorem q_window_le {Y d : ℝ} {n k : ℕ} (hk : k<n) :
    (2:ℝ)^k*window Y d k ≤ 2*π*Y*d+(2:ℝ)^(n-1)*84 := by
  rw [window,mul_add,GBLinnikDyadicParameters.core_mul]
  apply add_le_add le_rfl
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) pad_upper
    (by linarith [GBLinnikDyadicParameters.pad_ge]) (by positivity)

#print axioms pref_upper
#print axioms body_factor
#print axioms vertical_factor
end GBLinnikDyadicPaddedScalar
