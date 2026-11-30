import GBLinnikWeilDirichletPrime
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real Complex Filter
open scoped Topology
namespace GBLinnikWeilEulerBound
open GBLinnikWeilPrimeBridge GBLinnikWeilDirichletPrime

lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ √x := by
  have hs := Real.sqrt_pos.2 hx
  have h₀ := Real.log_le_sub_one_of_pos (show 0 < √x/2 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx.le] at h₀
  have ht := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  linarith

lemma rate2 {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖c χ n‖ * Real.exp (-(5/2:ℝ) * Real.log (n+1)) ≤ 1/((n:ℝ)+1)^2 := by
  let x : ℝ := (n:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hc : ‖c χ n‖ ≤ √x := by
    unfold c
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc
      _ ≤ 1 * ArithmeticFunction.vonMangoldt (n+1) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ √x := by
        rw [one_mul]
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        simpa [x, Nat.cast_add, Nat.cast_one] using log_le_sqrt hx
  rw [show Real.log ((n:ℝ)+1) = Real.log x by rfl]
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ← Real.exp_add,
    show Real.log x*(1/2) + -(5/2)*Real.log x = Real.log x * (-2) by ring,
    ← Real.rpow_def_of_pos hx, Real.rpow_neg hx.le, Real.rpow_two, one_div]

theorem norm_right_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖-deriv (DirichletCharacter.LFunction χ) (s (5/2) t) /
        DirichletCharacter.LFunction χ (s (5/2) t)‖ ≤ (3/4:ℝ) := by
  let b (n : ℕ) := ‖c χ n‖ * Real.exp (-(5/2:ℝ)*Real.log (n+1))
  have hb : Summable b := absolute_series χ (by norm_num)
  rw [← euler_logDeriv χ (show 1 < (5/2:ℝ) by norm_num) t]
  have hab (n : ℕ) :
      ‖(c χ n * Real.exp (-(5/2:ℝ) * Real.log (n+1))) * e (Real.log (n+1)) t‖ = b n := by
    simp only [b, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  apply (norm_tsum_le_tsum_norm (by simp_rw [hab]; exact hb)).trans
  simp_rw [hab]
  have h0 : b 0 = 0 := by simp [b, c]
  have h1 : b 1 ≤ (1/4:ℝ) := (rate2 χ 1).trans (by norm_num)
  rw [hb.tsum_eq_zero_add, h0, zero_add, ((summable_nat_add_iff 1).2 hb).tsum_eq_zero_add]
  have hs : Summable (fun n : ℕ => b (n+2)) := (summable_nat_add_iff 2).2 hb
  have htail : (∑' n : ℕ, b (n+2)) ≤ (1/2:ℝ) := by
    apply le_of_tendsto hs.hasSum.tendsto_sum_nat
    apply Filter.Eventually.of_forall
    intro N
    calc
      ∑ n ∈ Finset.range N, b (n+2) ≤
          ∑ n ∈ Finset.range N, (1/((n:ℝ)+2) - 1/((n:ℝ)+3)) := by
        apply Finset.sum_le_sum
        intro n hn
        refine (rate2 χ (n+2)).trans ?_
        push_cast
        have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
        have h2 : 0 < (n:ℝ)+2 := by linarith
        have h3 : 0 < (n:ℝ)+3 := by linarith
        field_simp
        nlinarith
      _ ≤ _ := by
        rw [show (∑ n ∈ Finset.range N, (1/((n:ℝ)+2) - 1/((n:ℝ)+3))) =
             1/((0:ℝ)+2) - 1/((N:ℝ)+2) by
          let f (n : ℕ) : ℝ := 1/((n:ℝ)+2)
          rw [show (∑ n ∈ Finset.range N, (1/((n:ℝ)+2) - 1/((n:ℝ)+3))) =
            ∑ n ∈ Finset.range N, (f n - f (n+1)) by
              apply Finset.sum_congr rfl
              intro n hn
              unfold f
              push_cast
              ring, Finset.sum_range_sub']
          rfl]
        have hh : 0 ≤ 1/((N:ℝ)+2) := by positivity
        linarith
  linarith

#print axioms norm_right_le
end GBLinnikWeilEulerBound
