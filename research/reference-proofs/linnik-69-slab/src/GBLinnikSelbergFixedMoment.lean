import GBLinnikTransferAxisCap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum

open Finset MeasureTheory Set Real
noncomputable section
namespace GBLinnikSelbergFixedMoment
def A : ℚ := 101/1600
def pi0 : ℚ := 3.14159265
def shiftPow (n : ℕ) : ℚ :=
  ∑ j ∈ range (n+1), ((n.choose j:ℕ):ℚ)*A^(n-j)/(2*j+1)

def momCos (u : ℕ) : ℚ :=
  ∑ k ∈ range 32, (-1:ℚ)^k*((u:ℚ)*pi0)^(2*k)/(2*k).factorial*shiftPow (2*k)

def poly (u : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range 32, (-1:ℝ)^k*((u:ℝ)*(pi0:ℝ)*((A:ℝ)+x^2))^(2*k)/(2*k).factorial

theorem shiftPow_integral (n : ℕ) :
    (∫ x in (0:ℝ)..1, ((A:ℝ)+x^2)^n)=(shiftPow n:ℝ) := by
  have he (x : ℝ) : ((A:ℝ)+x^2)^n =
      ∑ j ∈ range (n+1), ((n.choose j:ℕ):ℝ)*(A:ℝ)^(n-j)*x^(2*j) := by
    rw [add_comm,add_pow]
    apply sum_congr rfl
    intro j hj
    rw [pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · unfold shiftPow
    push_cast [Rat.cast_sum]
    apply sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp
    ring
  · intro j hj
    apply Continuous.intervalIntegrable
    fun_prop

theorem poly_integral (u : ℕ) :
    (∫ x in (0:ℝ)..1, poly u x)=(momCos u:ℝ) := by
  unfold poly momCos
  rw [intervalIntegral.integral_finsetSum]
  · push_cast [Rat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have eq (x : ℝ) : (-1:ℝ)^i*((u:ℝ)*(pi0:ℝ)*((A:ℝ)+x^2))^(2*i)/(2*i).factorial =
        ((-1:ℝ)^i*((u:ℝ)*(pi0:ℝ))^(2*i)/(2*i).factorial)*((A:ℝ)+x^2)^(2*i) := by
      rw [mul_pow]
      ring
    simp_rw [eq,intervalIntegral.integral_const_mul,shiftPow_integral]
  · intro i hi
    apply Continuous.intervalIntegrable
    fun_prop

theorem cos_poly_error {u : ℕ} (hu : u≤4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |Real.cos ((u:ℝ)*π*((A:ℝ)+x^2))-poly u x|≤1/10^6 := by
  let y := (u:ℝ)*(pi0:ℝ)*((A:ℝ)+x^2)
  have hx2 : 0≤x^2 ∧ x^2≤1 := ⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  have huR : (u:ℝ)≤4 := by exact_mod_cast hu
  have hp : (0:ℝ) ≤ pi0 ∧ (pi0:ℝ)≤22/7 := by norm_num [pi0]
  have hb : (0:ℝ)≤(A:ℝ)+x^2 ∧ (A:ℝ)+x^2≤17/16+1/1000 := by
    constructor <;> norm_num [A] <;> linarith [hx2.1,hx2.2]
  have hy : 0≤y ∧ y≤14 := by
    refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg u) hp.1) hb.1,?_⟩
    unfold y
    exact (mul_le_mul (mul_le_mul huR hp.2 hp.1 (by norm_num)) hb.2 hb.1 (by norm_num)).trans (by norm_num)
  have hTaylor := GBLinnikTransfer.cos_rat_poly_enclosure (n:=32)
    (show |y|≤(14:ℝ) by simpa only [abs_of_nonneg hy.1] using hy.2) (by norm_num)
  have hP0 : 0≤π-(pi0:ℝ) := by norm_num [pi0]; linarith [Real.pi_gt_d20]
  have hP1 : π-(pi0:ℝ)≤1/10^8 := by norm_num [pi0]; linarith [Real.pi_lt_d20]
  have hX : |(u:ℝ)*π*((A:ℝ)+x^2)-y|≤1/10^7 := by
    have hh : (u:ℝ)*π*((A:ℝ)+x^2)-y=(u:ℝ)*(π-(pi0:ℝ))*((A:ℝ)+x^2) := by unfold y; ring
    rw [hh,abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hP0) hb.1)]
    exact (mul_le_mul (mul_le_mul huR hP1 hP0 (by norm_num)) hb.2 hb.1 (by norm_num)).trans (by norm_num)
  have ht := (Real.abs_cos_sub_cos_le _ _).trans hX
  have ineq : |Real.cos y-poly u x|≤1/10^7 := by
    exact hTaylor.trans (by norm_num [Nat.factorial])
  calc
    _ ≤ |Real.cos ((u:ℝ)*π*((A:ℝ)+x^2))-Real.cos y| + |Real.cos y-poly u x| :=
      abs_sub_le _ _ _
    _ ≤ 1/10^7+1/10^7 := add_le_add ht ineq
    _ ≤ _ := by norm_num

set_option maxHeartbeats 0 in
theorem moment_exact : (3/4:ℚ) - momCos 2 + momCos 4/4 ≤ 3/5 := by decide +kernel

private theorem identity (x : ℝ) :
    2*Real.sin x^4 = 3/4 - Real.cos (2*x) + Real.cos (4*x)/4 := by
  have h1 := Real.cos_two_mul x
  have h2 := Real.cos_two_mul (2*x)
  have h3 := Real.cos_sq_add_sin_sq x
  rw [show (4:ℝ)*x=2*(2*x) by ring]
  rw [h2,h1]
  nlinarith only [h3,sq_nonneg (Real.sin x),
    congrArg (fun z : ℝ => z*Real.cos x^2) h3,congrArg (fun z : ℝ => z*Real.sin x^2) h3]

set_option maxHeartbeats 2000000 in
theorem fixed_cap :
    (∫ x in (0:ℝ)..1, 2*Real.sin (π*((A:ℝ)+x^2))^4) ≤ 301/500 := by
  let f := fun x : ℝ => 2*Real.sin (π*((A:ℝ)+x^2))^4
  let g := fun x : ℝ => (3/4:ℝ)+2/10^6 - poly 2 x + poly 4 x/4
  have hCf : Continuous f := by unfold f; fun_prop
  have hCp (u : ℕ) : Continuous (poly u) := by
    unfold poly
    apply continuous_finsetSum
    intro k hk
    fun_prop
  have hCg : Continuous g := by
    unfold g
    exact (continuous_const.sub (hCp 2)).add ((hCp 4).div_const 4)
  have hpt (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : f x≤g x := by
    have h2 := abs_le.mp (cos_poly_error (u:=2) (by decide) hx)
    have h4 := abs_le.mp (cos_poly_error (u:=4) (by decide) hx)
    simp only [Nat.cast_ofNat] at h2 h4
    unfold f g
    rw [identity,show 2*(π*((A:ℝ)+x^2))=2*π*((A:ℝ)+x^2) by ring,
      show 4*(π*((A:ℝ)+x^2))=4*π*((A:ℝ)+x^2) by ring]
    linarith only [h2.1,h2.2,h4.1,h4.2]
  have hm := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (hCf.intervalIntegrable _ _) (hCg.intervalIntegrable _ _) hpt
  have hg : (∫ x in (0:ℝ)..1, g x)=3/4+2/10^6-(momCos 2:ℝ)+(momCos 4:ℝ)/4 := by
    unfold g
    rw [intervalIntegral.integral_add,
      intervalIntegral.integral_sub,intervalIntegral.integral_const,intervalIntegral.integral_div,
      poly_integral,poly_integral]
    · simp
    · exact continuous_const.intervalIntegrable _ _
    · exact (hCp 2).intervalIntegrable _ _
    · exact (continuous_const.sub (hCp 2)).intervalIntegrable _ _
    · exact ((hCp 4).div_const _).intervalIntegrable _ _
  rw [hg] at hm
  have hq := (Rat.cast_le (K:=ℝ)).mpr moment_exact
  push_cast at hq
  linarith only [hq,hm]

#print axioms fixed_cap
end GBLinnikSelbergFixedMoment
