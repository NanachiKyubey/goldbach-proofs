import Goldbach.LinnikMassAuxBasic
import Goldbach.PowerSavingRankRange

namespace Goldbach

open Finset Linnik LinnikMass MeasureTheory
open scoped Classical

noncomputable section

namespace LinnikMass

lemma e_zero : e 0 = 1 := by simp [e]

lemma integral_character (j : ℤ) :
    (∫ α, e ((j : ℝ) * α) ∂haar) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [haar, circle, e_zero, Measure.real, Real.volume_Ico]
  rw [if_neg hj]
  have hconst : (2 * (Real.pi : ℂ) * (j : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (by exact_mod_cast hj)) Complex.I_ne_zero
  have hform (α : ℝ) :
      e ((j : ℝ) * α) = Complex.exp (2 * (Real.pi : ℂ) * (j : ℂ) * Complex.I * α) := by
    unfold e
    push_cast
    congr 1
    ring
  have hone : e (j : ℝ) = 1 := (Fourier.e_eq_one_iff _).2 ⟨j, rfl⟩
  have hupper := hform 1
  rw [mul_one, hone] at hupper
  simp only [Complex.ofReal_one, mul_one] at hupper
  rw [haar, circle, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [hform]
  rw [integral_exp_mul_complex hconst]
  simp [← hupper]

private lemma gridAverage_character (p : ℕ) (hp : 0 < p) (j : ℤ) (hj : |j| < (p : ℤ)) :
    gridAverage p (fun k => e ((j : ℝ) * gridPoint p k)) = if j = 0 then 1 else 0 := by
  unfold gridAverage grid
  simp only [gridPoint, ← mul_div_assoc]
  rw [Fourier.sum_e_range p hp]
  have h : (p : ℤ) ∣ j ↔ j = 0 :=
    ⟨fun h => Int.eq_zero_of_abs_lt_dvd h hj, fun h => h ▸ dvd_zero _⟩
  simp [h, apply_ite (· / (p : ℂ)), Nat.ne_of_gt hp]

private lemma integral_poly_eq_grid {ι : Type*} (I : Finset ι) (c : ι → ℂ) (ν : ι → ℤ)
    (p : ℕ) (hp : 0 < p) (hν : ∀ i ∈ I, |ν i| < (p : ℤ)) :
    (∫ α, ∑ i ∈ I, c i * e ((ν i : ℝ) * α) ∂haar) =
      gridAverage p (fun k => ∑ i ∈ I, c i * e ((ν i : ℝ) * gridPoint p k)) := by
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  unfold gridAverage
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, ← mul_sum, mul_div_assoc]
  congr 1
  exact (integral_character (ν i)).trans ((gridAverage_character p hp _ (hν i hi)).symm)

private lemma integral_norm_sq_eq_grid {ι : Type*} (I : Finset ι) (c : ι → ℂ) (ν : ι → ℤ)
    (p : ℕ) (hp : 0 < p) (hν : ∀ i ∈ I, ∀ j ∈ I, |ν i - ν j| < (p : ℤ)) :
    let v := fun α => ∑ i ∈ I, c i * e ((ν i : ℝ) * α)
    (∫ α, ‖v α‖ ^ 2 ∂haar) = gridMean p (grid p) v := by
  dsimp only
  have hnorm (α : ℝ) :
      (↑(‖∑ i ∈ I, c i * e ((ν i : ℝ) * α)‖ ^ 2) : ℂ) =
      ∑ r ∈ I ×ˢ I, c r.1 * (starRingEnd ℂ) (c r.2) *
        e (((ν r.1 - ν r.2 : ℤ) : ℝ) * α) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, Fourier.conj_e, Int.cast_sub, sub_mul, sub_eq_add_neg, Fourier.e_add]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, gridMean, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [hnorm]
  exact integral_poly_eq_grid (I ×ˢ I) (fun r => c r.1 * (starRingEnd ℂ) (c r.2))
    (fun r => ν r.1 - ν r.2) p hp fun r hr =>
      hν _ (mem_product.mp hr).1 _ (mem_product.mp hr).2

end LinnikMass

theorem lk_step_variance_of : lk_step_variance := by
  intro hGRH
  obtain ⟨C, hC, hgrid⟩ := ps_step_window_of hGRH
  refine ⟨C, hC, ?_⟩
  intro X d H hX hd hH hspan
  let I := Icc 1 (Y X) ×ˢ range H
  let ν (r : ℕ × ℕ) : ℤ := (r.1 : ℤ) - (d : ℤ) * (r.2 : ℤ)
  have hpoly (α : ℝ) :
      stepError X d α * negativeBlock H ((d : ℝ) * α) =
        ∑ r ∈ I, (vM r.1 - unitDensity d r.1) * e ((ν r : ℝ) * α) := by
    have hstep : stepError X d α =
        ∑ n ∈ Icc 1 (Y X), (vM n - unitDensity d n) * e ((n : ℝ) * α) := by
      simp only [stepError, S, expSum, sub_mul, sum_sub_distrib]
    dsimp only [I]
    rw [hstep, negativeBlock, sum_mul, sum_product]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← Fourier.e_add]
    congr 2
    simp only [ν, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  have hrange (r : ℕ × ℕ) (hr : r ∈ I) : 1 - (X : ℤ) ≤ ν r ∧ ν r ≤ 2 * (X : ℤ) := by
    obtain ⟨hn, hj⟩ := mem_product.mp hr
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    have hprod : d * r.2 ≤ X :=
      (Nat.mul_le_mul_left d (Nat.le_of_lt (mem_range.mp hj))).trans hspan
    unfold Y at hn₂
    have hr₁ : (1 : ℤ) ≤ r.1 := by exact_mod_cast hn₁
    have hr₂ : (r.1 : ℤ) ≤ 2 * (X : ℤ) := by exact_mod_cast hn₂
    have hprod' : (d : ℤ) * r.2 ≤ (X : ℤ) := by exact_mod_cast hprod
    have hnonneg : 0 ≤ (d : ℤ) * r.2 := by positivity
    dsimp only [ν]
    omega
  have hsize : (3 : ℤ) * X < (P X : ℤ) := by
    have hx : (3 : ℤ) ≤ X := by exact_mod_cast hX
    unfold P
    push_cast
    nlinarith
  have hfromGrid : (∫ α, ‖stepError X d α * negativeBlock H ((d : ℝ) * α)‖ ^ 2 ∂haar) =
      gridMean (P X) (grid (P X)) (fun α => stepError X d α * negativeBlock H ((d : ℝ) * α)) := by
    simp only [hpoly, gridMean]
    apply integral_norm_sq_eq_grid I _ ν (P X) (by unfold P; positivity)
    intro r hr q hq
    obtain ⟨hr₁, hr₂⟩ := hrange r hr
    obtain ⟨hq₁, hq₂⟩ := hrange q hq
    rw [abs_lt]
    omega
  exact hfromGrid.le.trans (hgrid X d H hX hd hH hspan)

end
end Goldbach
