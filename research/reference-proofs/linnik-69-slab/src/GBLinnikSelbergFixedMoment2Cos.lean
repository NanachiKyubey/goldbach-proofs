import GBLinnikSelbergFixedMoment

open Real Finset Set MeasureTheory
noncomputable section
namespace GBLinnikSelbergFixedMoment2Cos
open GBLinnikSelbergFixedMoment (pi0)

def series (u : ℕ) (c : ℚ) : ℚ :=
  ∑ k ∈ range 32, (-1:ℚ)^k*((u:ℚ)*pi0*c)^(2*k)/(2*k).factorial / ((2*k:ℕ)+(5/2:ℚ))

def poly (u : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range 32, (-1:ℝ)^k*((u:ℝ)*(pi0:ℝ)*x)^(2*k)/(2*k).factorial

lemma poly_cont (u : ℕ) : Continuous (poly u) := by
  unfold poly
  apply continuous_finsetSum
  intro k hk; fun_prop

lemma cos_poly_error {u : ℕ} (hu : u≤4) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |Real.cos ((u:ℝ)*π*x)-poly u x|≤1/10^6 := by
  let y := (u:ℝ)*(pi0:ℝ)*x
  have huR : (u:ℝ)≤4 := by exact_mod_cast hu
  have hp : (0:ℝ) ≤ pi0 ∧ (pi0:ℝ)≤22/7 := by norm_num [pi0]
  have hy : 0≤y ∧ y≤14 := by
    refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg u) hp.1) hx.1,?_⟩
    unfold y
    exact (mul_le_mul (mul_le_mul huR hp.2 hp.1 (by norm_num)) hx.2 hx.1 (by norm_num)).trans (by norm_num)
  have hTaylor := GBLinnikTransfer.cos_rat_poly_enclosure (n:=32)
    (show |y|≤(14:ℝ) by simpa only [abs_of_nonneg hy.1] using hy.2) (by norm_num)
  have hP0 : 0≤π-(pi0:ℝ) := by norm_num [pi0]; linarith [Real.pi_gt_d20]
  have hP1 : π-(pi0:ℝ)≤1/10^8 := by norm_num [pi0]; linarith [Real.pi_lt_d20]
  have hX : |(u:ℝ)*π*x-y|≤1/10^7 := by
    have hh : (u:ℝ)*π*x-y=(u:ℝ)*(π-(pi0:ℝ))*x := by unfold y; ring
    rw [hh,abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hP0) hx.1)]
    exact (mul_le_mul (mul_le_mul huR hP1 hP0 (by norm_num)) hx.2 hx.1 (by norm_num)).trans (by norm_num)
  have hin : |Real.cos y-poly u x|≤1/10^7 := hTaylor.trans (by norm_num [Nat.factorial])
  calc
    _ ≤ |Real.cos ((u:ℝ)*π*x)-Real.cos y| + |Real.cos y-poly u x| := abs_sub_le _ _ _
    _ ≤ 1/10^7+1/10^7 := add_le_add ((Real.abs_cos_sub_cos_le _ _).trans hX) hin
    _ ≤ _ := by norm_num

lemma integral_monomial {c : ℝ} (hc : 0<c) (n : ℕ) :
    (∫ x in (0:ℝ)..c, x^n*x^(3/2:ℝ)) = c^n*c^(5/2:ℝ)/(n+(5/2:ℝ)) := by
  have hn : (0:ℝ)≤n := by positivity
  have he : (∫ x in (0:ℝ)..c, x^n*x^(3/2:ℝ)) = ∫ x in (0:ℝ)..c, x^((n:ℝ)+3/2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc.le
    intro x hx
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_add hx.1]
  rw [he,integral_rpow (Or.inl (by linarith)),show (n:ℝ)+3/2+1=(n:ℝ)+5/2 by ring,
    Real.zero_rpow (by linarith),sub_zero,Real.rpow_add hc,Real.rpow_natCast]

lemma poly_integral (u : ℕ) {c : ℚ} (hc : 0<c) :
    (∫ x in (0:ℝ)..(c:ℝ), poly u x*x^(3/2:ℝ)) = (c:ℝ)^(5/2:ℝ)*(series u c:ℝ) := by
  have hcp : (0:ℝ)<c := by exact_mod_cast hc
  unfold poly series
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast [Rat.cast_sum]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have eq (x : ℝ) :
          (-1:ℝ)^k*((u:ℝ)*(pi0:ℝ)*x)^(2*k)/(2*k).factorial*x^(3/2:ℝ) =
        ((-1:ℝ)^k*((u:ℝ)*(pi0:ℝ))^(2*k)/(2*k).factorial)*(x^(2*k)*x^(3/2:ℝ)) := by
      rw [mul_pow]
      ring
    simp_rw [eq,intervalIntegral.integral_const_mul,integral_monomial hcp,mul_pow]
    push_cast
    ring
  · intro i hi
    exact ((show Continuous (fun x : ℝ => (-1:ℝ)^i*((u:ℝ)*(pi0:ℝ)*x)^(2*i)/(2*i).factorial) by fun_prop).mul
      (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3/2))).intervalIntegrable _ _

def C (u : ℕ) (c : ℝ) : ℝ := ∫ x in (0:ℝ)..c, Real.cos ((u:ℝ)*π*x)*x^(3/2:ℝ)

lemma integral_error {u : ℕ} (hu : u≤4) {c : ℚ} (hc : 0<c) (hc' : c≤1) :
    |C u (c:ℝ)-(c:ℝ)^(5/2:ℝ)*(series u c:ℝ)|≤1/10^6 := by
  have hcp : (0:ℝ)<c := by exact_mod_cast hc
  have hc1 : (c:ℝ)≤1 := by exact_mod_cast hc'
  rw [← poly_integral u hc]
  unfold C
  have hp : Continuous (fun x : ℝ => x^(3/2:ℝ)) := Real.continuous_rpow_const
  have hcI : IntervalIntegrable (fun x : ℝ => Real.cos ((u:ℝ)*π*x)*x^(3/2:ℝ)) volume 0 (c:ℝ) := ((show Continuous (fun x : ℝ => Real.cos ((u:ℝ)*π*x)) by fun_prop).mul hp).intervalIntegrable (0:ℝ) (c:ℝ)
  have hpI : IntervalIntegrable (fun x : ℝ => poly u x*x^(3/2:ℝ)) volume 0 (c:ℝ) := ((poly_cont u).mul hp).intervalIntegrable (0:ℝ) (c:ℝ)
  rw [← intervalIntegral.integral_sub hcI hpI,← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=(c:ℝ)) (C:=(1/10^6:ℝ))
    (f:=fun x => Real.cos ((u:ℝ)*π*x)*x^(3/2:ℝ)-poly u x*x^(3/2:ℝ)) (by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := by
      rw [uIoc_of_le hcp.le] at hx
      exact ⟨hx.1.le,hx.2.trans hc1⟩
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx'.1 _)]
    exact (mul_le_mul_of_nonneg_right (cos_poly_error hu hx') (Real.rpow_nonneg hx'.1 _)).trans
      (mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one hx'.1 hx'.2 (by norm_num))))
  rw [sub_zero,abs_of_nonneg hcp.le] at h
  exact h.trans (mul_le_of_le_one_right (by norm_num) hc1)

end GBLinnikSelbergFixedMoment2Cos
#print axioms GBLinnikSelbergFixedMoment2Cos.integral_error
