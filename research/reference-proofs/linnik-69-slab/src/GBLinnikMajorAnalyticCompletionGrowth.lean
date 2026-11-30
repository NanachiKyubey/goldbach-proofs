import GBLinnikMajorAnalyticGammaGrowth
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.PSeries

open Complex DirichletCharacter
namespace GBLinnikMajorAnalyticCompletionGrowth
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticGammaGrowth GBLinnikMajorAnalyticDirichletStrip

theorem char_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q)‖ ≤ 1 := by
  by_cases hn : IsUnit (n : ZMod q)
  · rw [← hn.unit_spec]
    exact le_of_eq (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity hn.unit))
  · simp [MulChar.map_nonunit χ hn]

theorem right_LFunction_uniform {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 2 ≤ s.re → ‖χ.LFunction s‖ ≤ B := by
  let W (n : ℕ) := 1/((n:ℝ)^2)
  have hsumm : Summable W := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine ⟨∑' n, W n, tsum_nonneg (fun _ => by unfold W; positivity),?_⟩
  intro s hs
  rw [χ.LFunction_eq_LSeries (by linarith : 1 < s.re)]
  unfold LSeries
  have hM (n : ℕ) : ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n‖ ≤ W n := by
    by_cases h : n = 0
    · subst n
      simp [W]
    · rw [LSeries.term_of_ne_zero h, norm_div, ← Complex.ofReal_natCast,
        norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h)]
      have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hC := Real.rpow_le_rpow_of_exponent_le hn hs
      rw [Real.rpow_two] at hC
      exact (div_le_div_of_nonneg_right (char_norm_le_one χ n) (by positivity)).trans
        (one_div_le_one_div_of_le (by positivity) hC)
  have hN := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hM hsumm
  exact (norm_tsum_le_tsum_norm hN).trans (hN.tsum_le_tsum hM hsumm)

theorem gammaFactor_right {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖χ.gammaFactor s‖ ≤ 2*Real.exp ((‖s‖+1)*Real.log (‖s‖+1)) := by
  have hn : 1 ≤ ‖s‖ := by linarith [Complex.re_le_norm s]
  have hpi : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hΓ (z : ℂ) (hz₀ : 1 ≤ (z/2).re) (hz₁ : (z/2).re ≤ ‖s‖+1) :
      ‖Complex.Gammaℝ z‖ ≤ 2*Real.exp ((‖s‖+1)*Real.log (‖s‖+1)) := by
    rw [Gammaℝ_def,norm_mul]
    have ha : ‖(Real.pi:ℂ)^(-z/2)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos,← Real.rpow_zero Real.pi]
      apply Real.rpow_le_rpow_of_exponent_le hpi
      have he (w : ℂ) : (w/2).re = w.re/2 := Complex.div_ofReal_re w 2
      rw [he,neg_re]
      rw [he] at hz₀
      linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans
      (gamma_upper_shape _ hz₀ hz₁ hn)
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    apply hΓ
    · change 1 ≤ (s/((2:ℝ):ℂ)).re
      rw [div_ofReal_re]
      linarith
    · change (s/((2:ℝ):ℂ)).re ≤ _
      rw [div_ofReal_re]
      linarith [Complex.re_le_norm s]
  · rw [ho.gammaFactor_def]
    apply hΓ
    · change 1 ≤ ((s+1)/((2:ℝ):ℂ)).re
      rw [div_ofReal_re,add_re,one_re]
      linarith
    · change ((s+1)/((2:ℝ):ℂ)).re ≤ _
      rw [div_ofReal_re,add_re,one_re]
      linarith [Complex.re_le_norm s]

/-- Right half-plane growth bound with explicit dependence on conductor. -/
theorem completion_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖completion χ s‖ ≤ C *
        Real.exp ((‖s‖+1) * (Real.log (‖s‖+1)+Real.log q)) := by
  obtain ⟨B,hB,hb⟩ := right_LFunction_uniform χ
  refine ⟨2*B,by positivity,?_⟩
  intro s hs
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  have hg := gamma_nonzero χ (show 0 < s.re by linarith)
  have hc := (div_eq_iff hg).mp ((χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hz)).symm)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQ : ‖(q:ℂ)^(s/2)‖ ≤ Real.exp ((‖s‖+1)*Real.log q) := by
    rw [← Complex.ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ)<q),
      mul_comm (‖s‖+1), ← Real.rpow_def_of_pos (by linarith : (0:ℝ)<q)]
    apply Real.rpow_le_rpow_of_exponent_le hq
    change (s/((2:ℝ):ℂ)).re ≤ _
    rw [div_ofReal_re]
    linarith [Complex.re_le_norm s]
  unfold completion
  rw [hc,norm_mul,norm_mul]
  have h := mul_le_mul hQ
    (mul_le_mul (hb s hs) (gammaFactor_right χ hs) (norm_nonneg _) hB)
    (by positivity) (Real.exp_pos _).le
  refine h.trans_eq ?_
  rw [mul_add,Real.exp_add]
  ring

end GBLinnikMajorAnalyticCompletionGrowth
#print axioms GBLinnikMajorAnalyticCompletionGrowth.completion_right
