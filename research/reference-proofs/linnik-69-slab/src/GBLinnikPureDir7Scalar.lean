import GBLinnikWeilExpCertificate

open GBLinnikWeilExpCertificate
namespace GBLinnikPureDir7
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def rateQ : ℚ := 1419067 / 10^6

theorem exp_rate : (rateQ:ℝ) ≤ Real.exp (7/20) := by
  have h : rateQ ≤ qSum (7/20) 12 := by decide +kernel
  refine ((Rat.cast_le (K:=ℝ)).mpr h).trans ?_
  rw [sum_cast]
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using (Real.sum_le_exp_of_nonneg (x:=7/20) (by norm_num) 12)

theorem exp_scaled {x : ℚ} {A : ℕ} (hx : 0≤x)
    (hA : (A:ℚ)/10^8 ≤ qSum (x/128) 24) :
    ((A:ℝ)/10^8)^128 ≤ Real.exp (x:ℝ) := by
  have hA' : (A:ℝ)/10^8 ≤ Real.exp ((x:ℝ)/128) := by
    have hc := (Rat.cast_le (K:=ℝ)).mpr hA
    push_cast [sum_cast] at hc
    exact hc.trans (Real.sum_le_exp_of_nonneg (div_nonneg (by exact_mod_cast hx) (by norm_num)) _)
  calc
    _ ≤ (Real.exp ((x:ℝ)/128))^128 := pow_le_pow_left₀ (by positivity) hA' _
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring

theorem coefficient_from_scalars (m a s : ℕ) (ε z x e : ℝ)
    (hε : 0 ≤ ε) (he : e ≤ ε*(rateQ:ℝ)^s)
    (hz : x+(7/20:ℝ)*(s:ℝ) ≤ z)
    (hp : ((a:ℝ)/10^8)^128 ≤ Real.exp x)
    (hm : (m:ℝ)*1411 ≤ ((a:ℝ)/10^8)^128*e) :
    (m:ℝ)*Real.exp (-z) ≤ ε*(1/1411) := by
  have hf : (rateQ:ℝ)^s ≤ Real.exp ((7/20:ℝ)*(s:ℝ)) := by
    rw [mul_comm,Real.exp_nat_mul]
    apply pow_le_pow_left₀ _ exp_rate s
    norm_num [rateQ]
  have h1 : (m:ℝ)*1411 ≤ Real.exp z * ε := by
    refine hm.trans ?_
    calc
      _ ≤ ((a:ℝ)/10^8)^128 * (ε*(rateQ:ℝ)^s) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ Real.exp x * (ε*Real.exp ((7/20:ℝ)*(s:ℝ))) :=
        mul_le_mul hp (mul_le_mul_of_nonneg_left hf hε) (by unfold rateQ; positivity) (by positivity)
      _ = Real.exp (x+(7/20:ℝ)*(s:ℝ))*ε := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) hε
  rw [Real.exp_neg,←div_eq_mul_inv,←div_eq_mul_one_div]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).mpr (by simpa [mul_comm] using h1)

end GBLinnikPureDir7

#print axioms GBLinnikPureDir7.coefficient_from_scalars
