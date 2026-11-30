import GBLinnikMajorAnalyticCompactArcTriangle

open MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactFullQ
open GBLinnikMajorAnalyticCompactUniform GBLinnikMajorAnalyticCompactCorrections
open GBLinnikMajorAnalyticCompactArcTriangle GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticCompactGauss GBLinnikMajorAnalyticCompactParseval
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikFourier
noncomputable section

def arcNorm {ι : Type*} (s : Finset ι) (L : ℝ) (F : ι→ℝ→ℂ) : ℝ :=
    √(∫ β in -L..L, ∑ a ∈ s, ‖F a β‖^2)

lemma mix_continuous {q : ℕ} [NeZero q] (a : ZMod q) (x : DirichletCharacter ℂ q→ℝ→ℂ)
    (hc : ∀ χ, Continuous (x χ)) : Continuous (fun β => mix a (x · β)) := by
  unfold mix
  apply Continuous.div_const
  exact continuous_finsetSum _ fun χ _ => continuous_const.mul (hc χ)

lemma bad_continuous {q N : ℕ} (a : ZMod q) : Continuous (bad N q a.val) := by
  unfold bad
  apply continuous_finsetSum
  intro n _
  by_cases h : n.Coprime q
  · simpa only [if_pos h] using (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))
  simp only [if_neg h]
  have hw : Continuous (fun β => wave (n:ℤ) ((a.val:ℝ)/q+β)) := by
    unfold wave
    fun_prop
  exact continuous_const.mul hw

/-- Complete per-q normalized Gauss energy with both nonunit losses explicitly
charged, before the separate continuum-to-discrete main term replacement. -/
theorem actual_arc {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hGRH : rightNonvanishing) (hN : 0<N) {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    arcNorm s L (centeredPrime N) ≤
      √(q:ℝ)*cap N q L U + 2*(√((q:ℝ)*(2*L))*boundLevel q N) := by
  let F (a : ZMod q) (β : ℝ) := mix a (fun χ => primitiveCentered χ N β)
  let G (a : ZMod q) (β : ℝ) := mix a (fun χ => errorLevel χ N β)
  let H (a : ZMod q) := bad N q a.val
  have hF (a : ZMod q) : Continuous (F a) := by
    apply mix_continuous
    intro χ
    letI := conductor_neZero χ
    exact center_continuous χ.primitiveCharacter
  have hG (a : ZMod q) : Continuous (G a) := by
    apply mix_continuous
    intro χ
    letI := conductor_neZero χ
    exact (center_continuous χ).sub (center_continuous χ.primitiveCharacter)
  have hH (a : ZMod q) : Continuous (H a) := bad_continuous a
  have he : (centeredPrime N : ZMod q → ℝ → ℂ) = fun a β => F a β+G a β+H a β := by
    funext a β
    exact actual_decomposition N a β
  have h1 := arc_triangle s hL F G hF hG
  have h2 := arc_triangle s hL (fun a β => F a β+G a β) H (fun a => (hF a).add (hG a)) hH
  have hT (q : ℕ) : 0≤(q:ℝ) := by positivity
  have hb : 0≤boundLevel q N := by
    unfold boundLevel
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hN))
  have hcap : 0≤cap N q L U := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (GBLinnikMajorAnalyticCompactL2.vert_nonneg hU) (Real.sqrt_nonneg _))
  have hA : arcNorm s L F ≤ √(q:ℝ)*cap N q L U := by
    rw [← Real.sqrt_sq hcap,← Real.sqrt_mul (hT q)]
    exact Real.sqrt_le_sqrt (primitive_arc s hGRH hN hL hU hV)
  have hB : arcNorm s L G ≤ √((q:ℝ)*(2*L))*boundLevel q N := by
    rw [← Real.sqrt_sq hb,← Real.sqrt_mul (show 0≤(q:ℝ)*(2*L) by positivity)]
    exact Real.sqrt_le_sqrt (induction_arc s hN hL)
  have hC : arcNorm s L H ≤ √((q:ℝ)*(2*L))*boundLevel q N := by
    rw [← Real.sqrt_sq hb,← Real.sqrt_mul (show 0≤(q:ℝ)*(2*L) by positivity)]
    exact Real.sqrt_le_sqrt (bad_arc s hN hL)
  rw [he]
  change arcNorm s L (fun a β => F a β+G a β+H a β) ≤ _
  calc
    _ ≤ arcNorm s L (fun a β => F a β+G a β)+arcNorm s L H := h2
    _ ≤ (arcNorm s L F+arcNorm s L G)+arcNorm s L H := add_le_add h1 le_rfl
    _ ≤ _ := by linarith only [hA,hB,hC]

end
end GBLinnikMajorAnalyticCompactFullQ
#print axioms GBLinnikMajorAnalyticCompactFullQ.actual_arc
