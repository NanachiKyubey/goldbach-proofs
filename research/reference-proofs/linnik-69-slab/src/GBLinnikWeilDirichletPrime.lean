import GBLinnikWeilPrimeBridge
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

noncomputable section
open Real Complex MeasureTheory
open scoped FourierTransform BigOperators ArithmeticFunction
namespace GBLinnikWeilDirichletPrime
open GBLinnikWeilPrimeBridge

def c {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n+1 : ℕ) * (ArithmeticFunction.vonMangoldt (n+1) : ℂ)

def s (σ t : ℝ) : ℂ := ↑σ + ↑t * Complex.I

lemma re_s (σ t : ℝ) : (s σ t).re = σ := by simp [s]

lemma term_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ) :
    LSeries.term (fun m : ℕ => χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) (s σ t) (n+1) =
      (c χ n * Real.exp (-σ * Real.log (n+1))) * e (Real.log (n+1)) t := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Nat.succ_ne_zero n), ← Complex.natCast_log]
  unfold c e s
  rw [Complex.ofReal_exp, mul_assoc (χ _ * _) _, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma absolute_series {q : ℕ} (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖c χ n‖ * Real.exp (-σ * Real.log (n + 1))) := by
  have h := χ.LSeriesSummable_twist_vonMangoldt (s := s σ 0) (by rwa [re_s])
  change Summable (LSeries.term (fun m : ℕ => χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) (s σ 0)) at h
  have hs := (summable_nat_add_iff 1).2 h.norm
  simpa only [term_shift, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using hs

lemma euler_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    (∑' n : ℕ, (c χ n * Real.exp (-σ * Real.log (n+1))) * e (Real.log (n+1)) t) =
      -deriv (DirichletCharacter.LFunction χ) (s σ t) / DirichletCharacter.LFunction χ (s σ t) := by
  have hr : 1 < (s σ t).re := by rwa [re_s]
  rw [χ.deriv_LFunction_eq_deriv_LSeries hr, χ.LFunction_eq_LSeries hr,
    ← χ.LSeries_twist_vonMangoldt_eq hr]
  have h := χ.LSeriesSummable_twist_vonMangoldt hr
  change Summable (LSeries.term (fun m : ℕ => χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) (s σ t)) at h
  change _ = ∑' n, LSeries.term (fun m : ℕ => χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) (s σ t) n
  rw [h.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  exact tsum_congr (fun n => (term_shift χ σ t n).symm)

theorem pair_actual_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a τ σ V : ℝ) (hσ : 1 < σ) (W : ℝ → ℝ)
    (hW : Function.Even W) (hf : Continuous (test a τ W)) (hi : Integrable (test a τ W))
    (hF : Integrable (𝓕 (test a τ W))) (ha : a = σ - 1/2) (hV : ∀ u > V, W u = 0) :
    (∫ t : ℝ, J (test a τ W) t *
      (-deriv (DirichletCharacter.LFunction χ) (s σ t) / DirichletCharacter.LFunction χ (s σ t))) =
      ∑ n ∈ Finset.range ⌊Real.exp V⌋₊, (2 * Real.pi : ℝ) •
        (c χ n * e (Real.log (n+1)) τ * W (Real.log (n+1)) * Real.exp (-Real.log (n+1) / 2)) := by
  have he := finite_log_penalty a τ σ V W hW hf hi hF ha hV (c χ) (absolute_series χ hσ)
  rw [← he]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← euler_logDeriv χ hσ t, tsum_mul_left]

#print axioms pair_actual_euler
end GBLinnikWeilDirichletPrime
