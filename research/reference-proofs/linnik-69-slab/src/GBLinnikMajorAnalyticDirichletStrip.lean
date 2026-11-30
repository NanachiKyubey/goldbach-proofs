import GBLinnikMajorAnalyticMellinStrip

open Complex DirichletCharacter HurwitzZeta Finset
namespace GBLinnikMajorAnalyticDirichletStrip
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticMellinStrip

/-- The actual primitive completed function is bounded on every fixed vertical
strip, via the two entire Hurwitz Mellin kernels already in Mathlib. -/
theorem completion_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completion χ s‖ ≤ C := by
  classical
  choose E hE hEbound using fun j : ZMod q => even_strip (ZMod.toAddCircle j) a b
  choose O hO hObound using fun j : ZMod q => odd_strip (ZMod.toAddCircle j) a b
  let K₁ := ∑ j : ZMod q, ‖χ j‖ * E j
  let K₂ := ∑ j : ZMod q, ‖χ j‖ * O j
  have hK₁ : 0 ≤ K₁ := sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hE j)
  have hK₂ : 0 ≤ K₂ := sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hO j)
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpos : 0 < (q:ℝ) := by linarith
  have hq₁ : q ≠ 1 := fun he => hχ (DirichletCharacter.level_one' χ he)
  refine ⟨(q:ℝ)^(b/2) * ((q:ℝ)^(-a)*K₁ + (q:ℝ)^(-a)*K₂), by positivity, ?_⟩
  intro s ha hb
  have hE' : ‖∑ j : ZMod q, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤ K₁ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hEbound j s ha hb) (norm_nonneg _)
  have hO' : ‖∑ j : ZMod q, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ ≤ K₂ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hObound j s ha hb) (norm_nonneg _)
  have hQ₁ : ‖(q:ℂ)^(s/2)‖ ≤ (q:ℝ)^(b/2) := by
    rw [← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hqpos]
    apply Real.rpow_le_rpow_of_exponent_le hq
    change (s/((2:ℝ):ℂ)).re ≤ _
    rw [div_ofReal_re]
    linarith
  have hQ₂ : ‖(q:ℂ)^(-s)‖ ≤ (q:ℝ)^(-a) := by
    rw [← Complex.ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hqpos,neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hC : ‖χ.completedLFunction s‖ ≤ (q:ℝ)^(-a)*K₁+(q:ℝ)^(-a)*K₂ := by
    unfold DirichletCharacter.completedLFunction
    simp only [ZMod.completedLFunction_eq,χ.map_zero' hq₁,χ.sum_eq_zero_of_ne_one hχ,
      mul_zero,mul_zero,zero_div,zero_div,sub_zero,sub_zero]
    unfold ZMod.completedLFunction₀
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul]
      exact mul_le_mul hQ₂ hE' (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul hQ₂ hO' (norm_nonneg _) (by positivity)
  unfold completion
  rw [norm_mul]
  exact mul_le_mul hQ₁ hC (norm_nonneg _) (by positivity)

end GBLinnikMajorAnalyticDirichletStrip

#print axioms GBLinnikMajorAnalyticDirichletStrip.completion_strip
