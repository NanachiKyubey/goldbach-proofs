import Goldbach.LinnikMassAuxBasic

namespace Goldbach.LinnikMass

open Finset Linnik MeasureTheory
open scoped Classical

noncomputable section

lemma fejer_weight_nonneg (L : ℕ) (j : ℤ) : 0 ≤ fejerW L j :=
  le_max_left _ _

lemma fejer_weight_le_one (L : ℕ) (j : ℤ) : fejerW L j ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma fejer_complex (L : ℕ) (α : ℝ) :
    (fejerKernel L α : ℂ) =
      ∑ j ∈ Icc (-(L : ℤ)) L, (fejerW L j : ℂ) * e ((j : ℝ) * α) := by
  let J := Icc (-(L : ℤ)) (L : ℤ)
  let f (j : ℤ) : ℂ := (fejerW L j : ℂ) * e ((j : ℝ) * α)
  have hf (j : ℤ) : (starRingEnd ℂ) (f j) = f (-j) := by
    simp only [f, map_mul, Complex.conj_ofReal, Fourier.conj_e, fejerW, Int.cast_neg, abs_neg, neg_mul]
  have hs : (starRingEnd ℂ) (∑ j ∈ J, f j) = ∑ j ∈ J, f j := by
    rw [map_sum]
    simp only [hf]
    refine sum_nbij' (fun j : ℤ => -j) (fun j : ℤ => -j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · simp
    · simp
    · simp
  apply Complex.ext
  · simp [fejerKernel, Complex.re_sum, Complex.mul_re]
  · exact ((Complex.conj_eq_iff_im.mp hs) : (∑ j ∈ J, f j).im = 0).symm

lemma fejer_even (L : ℕ) (α : ℝ) : fejerKernel L (-α) = fejerKernel L α := by
  unfold fejerKernel
  refine sum_congr rfl fun j _ => ?_
  rw [mul_neg, ← Fourier.conj_e]
  rfl

lemma rowKernel_nonneg (M Z : ℕ) (α γ : ℝ) : 0 ≤ rowKernel M Z α γ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg _ _

lemma rowKernel_symm (M Z : ℕ) (α γ : ℝ) : rowKernel M Z α γ = rowKernel M Z γ α := by
  unfold rowKernel
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
  rw [show (n' : ℝ) * α - (n : ℝ) * γ =
    -((n : ℝ) * γ - (n' : ℝ) * α) by ring, fejer_even]

lemma card_Ico_double (Z : ℕ) : (Ico Z (2 * Z)).card = Z := by
  rw [Nat.card_Ico]
  omega

@[fun_prop] lemma continuous_dirBlock (Z : ℕ) : Continuous (dirBlock Z) := by
  unfold dirBlock
  fun_prop

lemma dirBlock_eq_intervalGeom (Z : ℕ) (y : ℝ) :
    dirBlock Z y = intervalGeom Z Z y := by
  unfold dirBlock intervalGeom
  refine sum_nbij' (fun n : ℕ => (n : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · simp
  · intro n hn
    exact Int.toNat_of_nonneg (by have := (mem_Ico.mp hn).1; omega)
  · simp

lemma integrable_haar_prod_restrict {V : Type*} [NormedAddCommGroup V] {g : ℝ × ℝ → V}
    (hg : Continuous g) (E : Set ℝ) : Integrable g ((haar.restrict E).prod (haar.restrict E)) := by
  have h : haar.restrict E ≤ (volume : Measure ℝ).restrict (Set.Icc 0 1) :=
    Measure.restrict_le_self.trans (Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)
  apply Integrable.mono_measure _ (Measure.prod_mono h h)
  rw [Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end
end Goldbach.LinnikMass
