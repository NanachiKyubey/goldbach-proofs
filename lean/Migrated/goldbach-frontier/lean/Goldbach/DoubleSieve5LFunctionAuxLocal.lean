import Goldbach.DoubleSieveTwistLocal
import Goldbach.DoubleSieveTwistPerron

/-!
The bounds on the logarithmic derivative needed for three-lines interpolation.
For the primitive principal character, the pole is removed before interpolation.
-/

open Complex DirichletCharacter ArithmeticFunction Filter Set Topology

namespace Goldbach.DS5LFunction

/-- GRH and the classical nonvanishing on the line `Re s = 1` together
give nonvanishing at every point to the right of the critical line where
the character L-function is holomorphic. -/
theorem lFunction_ne_zero (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re)
    (hp : χ ≠ 1 ∨ s ≠ 1) : LFunction χ s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h | h
  · intro he
    have := H q χ s (by linarith) h he
    linarith
  · exact LFunction_ne_zero_of_one_le_re χ hp h

/-- The entire function used for interpolation, with the principal pole removed. -/
noncomputable def regularL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

theorem differentiable_regularL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regularL χ) := by
  by_cases hχ : χ = 1
  · simpa [regularL, hχ] using differentiable_LFunctionTrivChar₁ q
  · simpa [regularL, hχ] using differentiable_LFunction hχ

theorem regularL_ne_zero (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re) : regularL χ s ≠ 0 := by
  by_cases hχ : χ = 1
  · by_cases hs1 : s = 1
    · rw [regularL, if_pos hχ, hs1]
      exact LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [regularL, if_pos hχ, LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (lFunction_ne_zero H 1 hs (.inr hs1))
  · rw [regularL, if_neg hχ]
    exact lFunction_ne_zero H χ hs (.inl hχ)

theorem regularL_logDeriv (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    logDeriv (regularL χ) s =
      logDeriv (LFunction χ) s + (if χ = 1 then 1 / (s - 1) else 0) := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [regularL, if_true, logDeriv_apply, deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1]
    rw [LFunctionTrivChar₁, Function.update_of_ne hs1]
    field_simp [sub_ne_zero.mpr hs1,
      lFunction_ne_zero H (1 : DirichletCharacter ℂ q) hs (.inr hs1)]
  · simp [regularL, hχ]

private theorem zero_re_le_half (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {w : ℂ} (h1 : w ≠ 1) (hw : LFunction χ w = 0) :
    w.re ≤ 1 / 2 := by
  by_contra! h
  exact lFunction_ne_zero H χ h (.inr h1) hw

/-- The local zero formula gives a single power of the logarithm throughout a
fixed strip on the zero-free side of the critical line. -/
theorem regularL_logDeriv_bound (H : DirichletLZerosOnLine) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖logDeriv (regularL χ) s‖ ≤ C * Real.log ((q : ℝ) * (|s.im| + 2)) := by
  obtain ⟨C, hC, hlocal⟩ := DSTwist.local_formula'
  refine ⟨C + C / δ, by positivity, fun q _ χ hχ => ?_⟩
  have haway (s : ℂ) (hl : 1 / 2 + δ ≤ s.re) (hr : s.re ≤ 2) (hs1 : s ≠ 1) :
      ‖logDeriv (regularL χ) s‖ ≤
        (C + C / δ) * Real.log ((q : ℝ) * (|s.im| + 2)) := by
    have hhalf : 1 / 2 < s.re := by linarith
    obtain ⟨Z, hZ, hmass, herr⟩ := hlocal q χ hχ s (by linarith) hr hs1
      (lFunction_ne_zero H χ hhalf (.inr hs1))
    have hsum := DSTwist.norm_sum_div_le Z (fun w => analyticOrderNatAt (LFunction χ) w) s hδ
      (fun w hw => by
        have hz := (hZ w).mp hw
        have hwr := zero_re_le_half H χ hz.2.1 hz.2.2
        exact (show δ ≤ (s - w).re by rw [sub_re]; linarith).trans
          ((le_abs_self _).trans (abs_re_le_norm _)))
    have hp : q = 1 ↔ χ = 1 := by
      constructor
      · rintro rfl
        exact DirichletCharacter.level_one χ
      · intro he
        simpa [he, IsPrimitive, conductor_one] using hχ.symm
    have heq : (if q = 1 then (1 : ℂ) / (s - 1) else 0) =
        if χ = 1 then 1 / (s - 1) else 0 := if_ctx_congr hp (fun _ => rfl) (fun _ => rfl)
    rw [heq, ← logDeriv_apply, ← regularL_logDeriv H χ hhalf hs1] at herr
    calc
      ‖logDeriv (regularL χ) s‖ ≤
          ‖logDeriv (regularL χ) s -
            ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)‖ +
          ‖∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)‖ :=
        le_trans (le_of_eq (congrArg norm (sub_add_cancel _ _).symm)) (norm_add_le _ _)
      _ ≤ _ := by
        apply (add_le_add herr (hsum.trans (div_le_div_of_nonneg_right hmass hδ.le))).trans
        exact le_of_eq (by ring)
  intro s hl hr
  rcases eq_or_ne s 1 with rfl | hs1
  · have hreg : Differentiable ℂ (regularL χ) := differentiable_regularL χ
    have hlog : ContinuousAt (logDeriv (regularL χ)) (1 : ℂ) :=
      (hreg.contDiff.continuous_deriv_one).continuousAt.div hreg.continuous.continuousAt
        (regularL_ne_zero H χ (by norm_num))
    have hb : ContinuousAt (fun z : ℂ =>
        (C + C / δ) * Real.log ((q : ℝ) * (|z.im| + 2))) 1 := by
      apply continuousAt_const.mul
      apply ContinuousAt.log (by fun_prop)
      simp [NeZero.ne q]
    have hneigh : {z : ℂ | 1 / 2 + δ < z.re ∧ z.re < 2} ∈ 𝓝 (1 : ℂ) :=
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
        (show (1 : ℂ).re ∈ Set.Ioo (1 / 2 + δ) 2 from ⟨by simp only [one_re]; linarith, by norm_num⟩))
    have hev : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ),
        ‖logDeriv (regularL χ) z‖ ≤ (C + C / δ) * Real.log ((q : ℝ) * (|z.im| + 2)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hneigh, self_mem_nhdsWithin] with z hz hz1
      exact haway z hz.1.le hz.2.le hz1
    exact le_of_tendsto_of_tendsto (hlog.norm.tendsto.mono_left nhdsWithin_le_nhds)
      (hb.tendsto.mono_left nhdsWithin_le_nhds) hev
  · exact haway s hl hr hs1

private theorem norm_lSeries_bound_of_re_eq {a b : ℕ → ℂ} {s : ℂ}
    (hs : s.re = 2) (hab : ∀ n, ‖a n‖ ≤ ‖b n‖) (hb : LSeriesSummable b 2) :
    ‖LSeries a s‖ ≤ ∑' n, ‖LSeries.term b 2 n‖ := by
  have h n : ‖LSeries.term a s n‖ ≤ ‖LSeries.term b 2 n‖ :=
    (LSeries.norm_term_le s (hab n)).trans
      (LSeries.norm_term_le_of_re_le_re b (by simp [hs]) n)
  have ha := Summable.of_nonneg_of_le (fun n => norm_nonneg (LSeries.term a s n)) h hb.norm
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum h hb.norm)

theorem lFunction_line_two : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ), s.re = 2 → ‖LFunction χ s‖ ≤ C := by
  have hs : LSeriesSummable (1 : ℕ → ℂ) 2 := LSeriesSummable_one_iff.mpr (by norm_num)
  refine ⟨1 + ∑' n, ‖LSeries.term (1 : ℕ → ℂ) 2 n‖,
    add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun n => norm_nonneg _),
    fun q _ χ s hs2 => ?_⟩
  rw [LFunction_eq_LSeries χ (by linarith)]
  exact (norm_lSeries_bound_of_re_eq hs2 (fun n => by simpa using χ.norm_le_one (n : ZMod q)) hs).trans
    (le_add_of_nonneg_left zero_le_one)

theorem regularL_logDeriv_line_two (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      s.re = 2 → ‖logDeriv (regularL χ) s‖ ≤ C := by
  have hs : LSeriesSummable (fun n => ((Λ n : ℝ) : ℂ)) 2 := LSeriesSummable_vonMangoldt (by norm_num)
  refine ⟨1 + ∑' n, ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) 2 n‖,
    add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun n => norm_nonneg _),
    fun q _ χ s hs2 => ?_⟩
  have h1 : 1 ≤ ‖s - 1‖ := by
    simpa [sub_re, hs2, show (2 : ℝ) - 1 = 1 by norm_num] using abs_re_le_norm (s - 1)
  have hs1 : s ≠ 1 := fun e => by rw [e] at hs2; norm_num at hs2
  have hP : ‖(if χ = 1 then (1 : ℂ) / (s - 1) else 0)‖ ≤ 1 := by
    split_ifs with h
    · rw [norm_div, norm_one, div_le_one (by linarith)]
      exact h1
    · simp
  have hL : ‖logDeriv (LFunction χ) s‖ ≤
      ∑' n, ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) 2 n‖ := by
    rw [← norm_neg, logDeriv_apply, DSTwist.neg_logDeriv_eq_LSeries χ (by linarith)]
    apply norm_lSeries_bound_of_re_eq hs2 (hb := hs)
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  rw [regularL_logDeriv H χ (by linarith) hs1, add_comm]
  exact (norm_add_le _ _).trans (add_le_add hP hL)

end Goldbach.DS5LFunction
