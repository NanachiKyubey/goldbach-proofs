import GBLinnikMinorInducedPointwise
import GBLinnikMinorNonunitScale
import Mathlib.Analysis.SpecificLimits.Normed

open Finset DirichletCharacter ArithmeticFunction
open scoped BigOperators
noncomputable section

namespace GBLinnikMinorInducedPointwise
open GBLinnikMajorAnalyticCompactGauss (gauss onUnits)
open GBLinnikMinorNonunitLaplace

def primitiveAverage {q : ℕ} [NeZero q] (P : ZMod q → ℂ) (n : ℕ) : ℂ :=
  (∑ χ : DirichletCharacter ℂ q, gauss P χ * χ.primitiveCharacter (n : ZMod χ.conductor)) /
    (q.totient:ℂ)

theorem average_eq_phase_of_coprime {q n : ℕ} [NeZero q] (h : n.Coprime q) (P : ZMod q → ℂ) :
    primitiveAverage P n = P (n : ZMod q) := by
  have H (χ : DirichletCharacter ℂ q) :
      χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n:ZMod q) := by
    have H := χ.primitiveCharacter_apply_of_isCoprime (show IsCoprime (n:ℤ) (q:ℤ) from h.cast)
    push_cast at H
    exact H
  unfold primitiveAverage
  simp_rw [H]
  rw [GBLinnikMajorAnalyticCompactGauss.expand]
  have hu := (ZMod.isUnit_iff_coprime n q).mpr h
  have hq : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [onUnits,ite_eq_left hu,mul_div_cancel_left₀ _ hq]

theorem scaled_tsum_error {q : ℕ} [NeZero q] {Y : ℝ} (hY : (10^22:ℝ)≤Y)
    (hq : (q:ℝ)≤(23/10:ℝ)*Real.sqrt Y) (P : ZMod q → ℂ) (hP : ∀ x, ‖P x‖≤1)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ vonMangoldt n * Real.exp (-(n:ℝ)/Y)) :
    ‖∑' n : ℕ, w n * (P (n:ZMod q) - primitiveAverage P n)‖ ≤
      (1/10^13:ℝ)*Y^(3/4:ℝ)*Real.log Y := by
  let f (n : ℕ) := w n * (P (n:ZMod q) - primitiveAverage P n)
  have hF (n : ℕ) : ‖f n‖ ≤ 2*term q Y n := by
    by_cases hc : n.Coprime q
    · change ‖w n * (P (n:ZMod q) - primitiveAverage P n)‖ ≤ _
      rw [average_eq_phase_of_coprime hc, sub_self, mul_zero, norm_zero,term,ite_eq_left hc,mul_zero]
    · have hb : ‖P (n:ZMod q) - primitiveAverage P n‖ ≤ 2 := by
        have hv : ‖primitiveAverage P n‖ ≤ 1 := primitive_unit_average_bound n P hP
        linarith [(norm_sub_le (P (n:ZMod q)) (primitiveAverage P n)).trans
          (add_le_add (hP _) hv)]
      change ‖w n * (P (n:ZMod q) - primitiveAverage P n)‖ ≤ _
      rw [norm_mul,term,ite_eq_right hc]
      exact (mul_le_mul (hw n) hb (norm_nonneg _) (by positivity)).trans_eq (mul_comm ..)
  have hs := (summable_term q hY).mul_left (2:ℝ)
  have hsn := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hF hs
  calc
    _ ≤ ∑' n : ℕ, ‖f n‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (2:ℝ)*term q Y n := Summable.tsum_le_tsum hF hsn hs
    _ ≤ _ := by rw [tsum_mul_left]; exact two_charges_scaled q hY hq

private theorem summable_coeff_norm {Y : ℝ} (hY : 0<Y) {z : ℂ} (hz : z.re=Y⁻¹) :
    Summable (fun n : ℕ => ‖(vonMangoldt n:ℂ)*Complex.exp (-(z*(n:ℂ)))‖) := by
  let r := Real.exp (-z.re)
  have hr0 : 0≤r := Real.exp_nonneg _
  have hr : ‖r‖<1 := by
    rw [Real.norm_of_nonneg hr0]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by rw [hz]; positivity))
  have hh := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hh
  rw [norm_mul,Complex.norm_exp,Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  have E : (-(z*(n:ℂ))).re=(n:ℝ)*(-z.re) := by simp [Complex.mul_re]; ring
  rw [E,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (vonMangoldt_le_nat n) (pow_nonneg hr0 _)

set_option maxHeartbeats 1500000 in
theorem laplace_spectral_error {q : ℕ} [NeZero q] {Y : ℝ} (hY : (10^22:ℝ)≤Y)
    (hq : (q:ℝ)≤(23/10:ℝ)*Real.sqrt Y) (ψ : AddChar (ZMod q) ℂ) {z : ℂ} (hz : z.re=Y⁻¹) :
    ‖(∑' n : ℕ, (vonMangoldt n:ℂ)*Complex.exp (-(z*(n:ℂ))) * ψ (n:ZMod q)) -
      (∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ψ * (∑' n : ℕ,
        (vonMangoldt n:ℂ)*Complex.exp (-(z*(n:ℂ))) * χ.primitiveCharacter (n : ZMod χ.conductor))) /
        (q.totient:ℂ)‖ ≤ (1/10^13:ℝ)*Y^(3/4:ℝ)*Real.log Y := by
  classical
  let P : ZMod q → ℂ := fun x => ψ x
  let w (n : ℕ) := (vonMangoldt n:ℂ)*Complex.exp (-(z*(n:ℂ)))
  have hYp : 0<Y := by linarith
  have hw := summable_coeff_norm hYp hz
  have hP (x : ZMod q) : ‖P x‖≤1 := by simp [P]
  have hv (n : ℕ) : ‖primitiveAverage P n‖≤1 := primitive_unit_average_bound n P hP
  have hm {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖≤1) : Summable (fun n => w n*f n) := by
    have hnorm (n : ℕ) : ‖w n * f n‖ ≤ ‖w n‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf n)
    have hss : Summable (fun n => ‖w n * f n‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm hw
    exact hss.of_norm
  have hχ (χ : DirichletCharacter ℂ q) :
      Summable (fun n => w n * χ.primitiveCharacter (n : ZMod χ.conductor)) :=
    hm (fun n => χ.primitiveCharacter.norm_le_one _)
  have hS :
      (∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ψ *
        (∑' n : ℕ, w n * χ.primitiveCharacter (n:ZMod χ.conductor))) /
        (q.totient:ℂ) = ∑' n : ℕ, w n * primitiveAverage P n := by
    simp_rw [GBLinnikMinorGaussNorm.gaussSum_inv_eq_unit, ← tsum_mul_left]
    change (∑ χ : DirichletCharacter ℂ q, ∑' n : ℕ, gauss P χ *
      (w n * χ.primitiveCharacter (n:ZMod χ.conductor))) / _ = _
    rw [← Summable.tsum_finsetSum (fun χ _ => (hχ χ).mul_left (gauss P χ)), ← tsum_div_const]
    refine tsum_congr fun n => ?_
    rw [primitiveAverage, ← mul_div_assoc,Finset.mul_sum]
    exact congrArg (fun x : ℂ => x/(q.totient:ℂ)) (Finset.sum_congr rfl (fun _ _ => by ring))
  change ‖(∑' n : ℕ, w n * P (n:ZMod q)) -
      (∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ψ *
        (∑' n : ℕ, w n * χ.primitiveCharacter (n:ZMod χ.conductor))) /
        (q.totient:ℂ)‖ ≤ _
  rw [hS, ← (hm (fun n => hP (n:ZMod q))).tsum_sub (hm hv)]
  simp_rw [← mul_sub]
  apply scaled_tsum_error hY hq P hP w
  intro n
  unfold w
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  congr 2
  rw [Complex.neg_re,Complex.mul_re,hz,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero]
  rw [div_eq_mul_inv]
  simp only [neg_mul, mul_neg, mul_comm, le_refl]

#print axioms laplace_spectral_error

end GBLinnikMinorInducedPointwise
