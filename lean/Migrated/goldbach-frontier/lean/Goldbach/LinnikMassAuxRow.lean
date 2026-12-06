import Goldbach.LinnikMassAuxFejer
import Goldbach.LinnikMassAuxVariance

namespace Goldbach.LinnikMass

open Finset Linnik Filter MeasureTheory
open scoped Classical

noncomputable section

private lemma integral_poly_twist (ρ : Coeff) (D : ℤ) :
    (∫ γ, poly ρ γ * e (-(D : ℝ) * γ) ∂haar) = ρ D := by
  unfold poly
  simp only [sum_mul]
  rw [integral_finsetSum _ (fun k _ => integrable_haar (by fun_prop))]
  calc
    _ = ∑ k ∈ ρ.support, if k = D then ρ k else 0 := by
      refine sum_congr rfl fun k _ => ?_
      have he (γ : ℝ) : ρ k * e ((k : ℝ) * γ) * e (-(D : ℝ) * γ) =
          ρ k * e (((k - D : ℤ) : ℝ) * γ) := by
        rw [mul_assoc, ← Fourier.e_add]
        congr 2
        push_cast
        ring
      simp_rw [he]
      rw [integral_const_mul, integral_character]
      by_cases hk : k = D <;> simp [hk, sub_eq_zero]
    _ = ρ D := by
      by_cases hD : D ∈ ρ.support
      · simp [hD]
      · simp [hD, Finsupp.notMem_support_iff.mp hD]

private lemma fejer_row_term (ρ : Coeff) (n n' : ℕ) (j : ℤ) (α : ℝ) :
    (∫ γ, e ((j : ℝ) * ((n : ℝ) * α - (n' : ℝ) * γ)) * poly ρ γ ∂haar) =
      ρ (j * (n' : ℤ)) * e ((n : ℝ) * ((j : ℝ) * α)) := by
  have he (γ : ℝ) :
      e ((j : ℝ) * ((n : ℝ) * α - (n' : ℝ) * γ)) * poly ρ γ =
        e ((n : ℝ) * ((j : ℝ) * α)) * (poly ρ γ * e (-((j * (n' : ℤ) : ℤ) : ℝ) * γ)) := by
    rw [show (j : ℝ) * ((n : ℝ) * α - (n' : ℝ) * γ) =
      (n : ℝ) * ((j : ℝ) * α) + -((j * (n' : ℤ) : ℤ) : ℝ) * γ by push_cast; ring,
      Fourier.e_add]
    ring
  rw [funext he]
  rw [integral_const_mul, integral_poly_twist, mul_comm]

lemma row_eq_complex (M Z : ℕ) (ρ : Coeff) (hReal : ∀ α, (poly ρ α).im = 0) (α : ℝ) :
    (row M Z ρ α : ℂ) =
      ∑ n' ∈ Ico Z (2*Z), ∑ j ∈ Icc (-((2*M : ℕ) : ℤ)) ((2*M : ℕ) : ℤ),
        (fejerW (2*M) j : ℂ) * ρ (j * (n' : ℤ)) * dirBlock Z ((j : ℝ)*α) := by
  let J := Icc (-((2*M : ℕ) : ℤ)) ((2*M : ℕ) : ℤ)
  let R := Ico Z (2*Z)
  have hpoly (γ : ℝ) : ((poly ρ γ).re : ℂ) = poly ρ γ := by
    apply Complex.ext <;> simp [hReal]
  have hkernel (γ : ℝ) : (↑(rowKernel M Z α γ * (poly ρ γ).re) : ℂ) =
      ∑ n ∈ R, ∑ n' ∈ R, ∑ j ∈ J, (fejerW (2*M) j : ℂ) *
        (e ((j : ℝ) * ((n : ℝ) * α - (n' : ℝ) * γ)) * poly ρ γ) := by
    simp only [Complex.ofReal_mul, rowKernel, Complex.ofReal_sum, hpoly, fejer_complex,
      J, R, sum_mul, mul_assoc]
  rw [row, ← integral_complex_ofReal]
  simp_rw [hkernel]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  calc
    _ = ∑ n ∈ R, ∑ n' ∈ R, ∑ j ∈ J, (fejerW (2*M) j : ℂ) *
          (ρ (j * (n' : ℤ)) * e ((n : ℝ) * ((j : ℝ) * α))) := by
      refine sum_congr rfl fun n _ => ?_
      rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
      refine sum_congr rfl fun n' _ => ?_
      rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, fejer_row_term]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n' _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [dirBlock, R, mul_sum, mul_assoc]

lemma continuous_row (M Z : ℕ) (ρ : Coeff) (hReal : ∀ α, (poly ρ α).im = 0) :
    Continuous (row M Z ρ) := by
  have he (α : ℝ) := congrArg Complex.re (row_eq_complex M Z ρ hReal α)
  simp only [Complex.ofReal_re] at he
  rw [funext he]
  fun_prop

private lemma dirBlock_neg_norm (Z : ℕ) (y : ℝ) :
    ‖dirBlock Z (-y)‖ = ‖dirBlock Z y‖ := by
  have h : dirBlock Z (-y) = (starRingEnd ℂ) (dirBlock Z y) := by
    simp only [dirBlock, map_sum, Fourier.conj_e, mul_neg]
  rw [h, Complex.norm_conj]

private lemma dirBlock_natAbs (Z : ℕ) (j : ℤ) (α : ℝ) :
    ‖dirBlock Z ((j : ℝ) * α)‖ = ‖dirBlock Z ((j.natAbs : ℝ) * α)‖ := by
  cases j with
  | ofNat j => rfl
  | negSucc j =>
    have he : (Int.negSucc j : ℝ) * α = -(((Int.negSucc j).natAbs : ℝ) * α) := by
      simp [Int.cast_negSucc, Nat.cast_succ]
      ring
    rw [he, dirBlock_neg_norm]

def rowDivisors (Z : ℕ) (D : ℤ) : Finset ℕ :=
  (Ico Z (2*Z)).filter fun n' => n' ∣ D.natAbs

private lemma row_nondiagonal (M Z : ℕ) (ρ : Coeff) (hReal : ∀ α, (poly ρ α).im = 0) (α : ℝ) :
    |row M Z ρ α - (Z : ℝ)^2 * (ρ 0).re| ≤
      ∑ n' ∈ Ico Z (2*Z), ∑ j ∈ (Icc (-((2*M : ℕ) : ℤ)) ((2*M : ℕ) : ℤ)).erase 0,
        ‖ρ (j * (n' : ℤ))‖ * ‖dirBlock Z ((j : ℝ)*α)‖ := by
  let J := Icc (-((2*M : ℕ) : ℤ)) ((2*M : ℕ) : ℤ)
  let R := Ico Z (2*Z)
  let a (n' : ℕ) (j : ℤ) : ℂ :=
    (fejerW (2*M) j : ℂ) * ρ (j * (n' : ℤ)) * dirBlock Z ((j : ℝ)*α)
  have hzero : (0 : ℤ) ∈ J := by simp [J]
  have hd : dirBlock Z 0 = (Z : ℂ) := by
    simp only [dirBlock, mul_zero, e_zero, sum_const, nsmul_eq_mul, card_Ico_double, mul_one]
  have hdiag (n' : ℕ) : (a n' 0).re = (ρ 0).re * Z := by
    simp [a, fejerW, hd, Complex.mul_re]
  have hrow : row M Z ρ α - (Z : ℝ)^2 * (ρ 0).re =
      ∑ n' ∈ R, ∑ j ∈ J.erase 0, (a n' j).re := by
    have he := congrArg Complex.re (row_eq_complex M Z ρ hReal α)
    simp only [Complex.ofReal_re, Complex.re_sum] at he
    change row M Z ρ α = ∑ n' ∈ R, ∑ j ∈ J, (a n' j).re at he
    rw [he]
    simp_rw [← add_sum_erase _ _ hzero, hdiag]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_Ico_double]
    ring
  rw [hrow, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n' _ => (norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun j _ => ?_
  have ha : ‖(a n' j).re‖ ≤ ‖a n' j‖ := Complex.abs_re_le_norm _
  refine ha.trans ?_
  dsimp only [a]
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (fejer_weight_nonneg _ _)]
  have hweight := mul_le_mul_of_nonneg_right (fejer_weight_le_one (2*M) j)
    (norm_nonneg (ρ (j * (n' : ℤ))))
  exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hweight) (norm_nonneg _)

lemma row_majorized_by_divisors (M Z : ℕ) (ρ : Coeff) (hZ : 1 ≤ Z)
    (hReal : ∀ α, (poly ρ α).im = 0) (α : ℝ) :
    |row M Z ρ α - (Z : ℝ)^2 * (ρ 0).re| ≤
      ∑ D ∈ ρ.support.erase 0, ‖ρ D‖ *
        ∑ n' ∈ rowDivisors Z D, ‖dirBlock Z (((D.natAbs / n' : ℕ) : ℝ)*α)‖ := by
  let J := (Icc (-((2*M : ℕ) : ℤ)) ((2*M : ℕ) : ℤ)).erase 0
  let R := Ico Z (2*Z)
  let g (D : ℤ) (n' : ℕ) : ℝ := ‖ρ D‖ * ‖dirBlock Z (((D.natAbs / n' : ℕ) : ℝ)*α)‖
  have hnonneg D n' : 0 ≤ g D n' := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (row_nondiagonal M Z ρ hReal α).trans ?_
  calc
    _ ≤ ∑ n' ∈ R, ∑ D ∈ (ρ.support.erase 0).filter (fun D => n' ∣ D.natAbs), g D n' := by
      refine sum_le_sum fun n' hn' => ?_
      have hn'₀ : 0 < n' := hZ.trans (mem_Ico.mp hn').1
      have hn'Z : (n' : ℤ) ≠ 0 := by exact_mod_cast hn'₀.ne'
      let f (j : ℤ) := j * (n' : ℤ)
      let S := J.filter fun j => f j ∈ ρ.support
      have hquot (j : ℤ) : (f j).natAbs / n' = j.natAbs := by
        simp [f, Int.natAbs_mul, Nat.mul_div_cancel _ hn'₀]
      have hf : Function.Injective f := fun _ _ h => mul_right_cancel₀ hn'Z h
      have hfS : S.image f ⊆ (ρ.support.erase 0).filter (fun D => n' ∣ D.natAbs) := by
        intro D hD
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hD
        obtain ⟨hjJ, hjρ⟩ := mem_filter.mp hj
        have hj₀ : j ≠ 0 := (mem_erase.mp hjJ).1
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero hj₀ hn'Z, hjρ⟩,
          by simp [f, Int.natAbs_mul, dvd_mul_left]⟩
      calc
        _ = ∑ j ∈ S, g (f j) n' := by
          simp only [S, sum_filter]
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : f j ∈ ρ.support
          · rw [if_pos hj]
            simp only [g, hquot, dirBlock_natAbs, f]
          · rw [if_neg hj, show ρ (f j) = 0 from Finsupp.notMem_support_iff.mp hj]
            simp
        _ = ∑ D ∈ S.image f, g D n' := by rw [sum_image hf.injOn]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hfS (fun D _ _ => hnonneg D n')
    _ = _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun D _ => ?_
      simp only [rowDivisors, sum_filter, mul_sum, R]
      refine sum_congr rfl fun n' _ => ?_
      split_ifs <;> simp [g]

end
end Goldbach.LinnikMass
