import GBLinnikMajorAnalyticCompletedZeros
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

open MeasureTheory Set Complex
namespace GBLinnikMajorAnalyticMellinStrip

/-- Endpoint L¹ real Mellin moments uniformly control an entire vertical strip. -/
theorem mellin_strip (f : ℝ → ℂ) (a b : ℝ)
    (hA : MellinConvergent f (a:ℂ)) (hB : MellinConvergent f (b:ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ C := by
  let kernel (u : ℂ) (x : ℝ) := (x:ℂ)^(u-1) • f x
  let g (x : ℝ) := ‖kernel (a:ℂ) x‖ + ‖kernel (b:ℂ) x‖
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hg : Integrable g μ := (Integrable.norm hA).add (Integrable.norm hB)
  refine ⟨∫ x, g x ∂μ, integral_nonneg (fun _ => by unfold g; positivity), ?_⟩
  intro s ha hb
  unfold mellin
  apply norm_integral_le_of_norm_le hg
  have hx₀ : ∀ᵐ x ∂μ, x ∈ Ioi 0 := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hx₀] with x hx
  have hx' : 0 < x := hx
  unfold g kernel
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re, ofReal_re]
  by_cases h : 1 ≤ x
  · have hh := Real.rpow_le_rpow_of_exponent_le h (by linarith : s.re-1 ≤ b-1)
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  · have hh := Real.rpow_le_rpow_of_exponent_ge hx' (le_of_not_ge h)
      (by linarith : a-1 ≤ s.re-1)
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))

theorem strong_fe_strip {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ s‖ ≤ C := by
  rw [hP.Λ_eq]
  exact mellin_strip P.f a b (hP.hasMellin (a:ℂ)).1 (hP.hasMellin (b:ℂ)).1

theorem even_strip (u : UnitAddCircle) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖HurwitzZeta.completedHurwitzZetaEven₀ u s‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair u
  have hP := P.isStrongFEPair_toStrongFEPair
  obtain ⟨C,hC,hB⟩ := mellin_strip P.toStrongFEPair.f (a/2) (b/2)
    (hP.hasMellin ((a/2:ℝ):ℂ)).1 (hP.hasMellin ((b/2:ℝ):ℂ)).1
  refine ⟨C/2,by positivity,?_⟩
  intro s ha hb
  have hRe : (s/2).re = s.re/2 := by
    change (s/((2:ℝ):ℂ)).re = _
    exact div_ofReal_re _ 2
  unfold HurwitzZeta.completedHurwitzZetaEven₀ WeakFEPair.Λ₀
  rw [norm_div, norm_ofNat]
  exact div_le_div_of_nonneg_right (hB (s/2) (by rw [hRe]; linarith)
    (by rw [hRe]; linarith)) (by norm_num)

theorem odd_strip (u : UnitAddCircle) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖HurwitzZeta.completedHurwitzZetaOdd u s‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := strong_fe_strip (HurwitzZeta.isStrong_hurwitzOddFEPair u)
    ((a+1)/2) ((b+1)/2)
  refine ⟨C/2,by positivity,?_⟩
  intro s ha hb
  have hRe : ((s+1)/2).re = (s.re+1)/2 := by
    change ((s+1)/((2:ℝ):ℂ)).re = _
    rw [div_ofReal_re, add_re,one_re]
  unfold HurwitzZeta.completedHurwitzZetaOdd
  rw [norm_div,norm_ofNat]
  exact div_le_div_of_nonneg_right (hB ((s+1)/2) (by rw [hRe]; linarith)
    (by rw [hRe]; linarith)) (by norm_num)

end GBLinnikMajorAnalyticMellinStrip
#print axioms GBLinnikMajorAnalyticMellinStrip.even_strip
#print axioms GBLinnikMajorAnalyticMellinStrip.odd_strip
