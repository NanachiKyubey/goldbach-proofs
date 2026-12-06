import Goldbach.DoubleSieve4SignsMain
import Goldbach.SieveRangeShellAuxFourier
import Goldbach.SieveRangeGapAuxPrime

/-! # Double sieve 4, module M2s: `ds4_weight_norm`

Copy of `DoubleSieveSignsNorm` (`ds_weight_norm_test`):
Parseval on the full grid and the pointwise bound `16000 log x` on a support of at most `X`
integers, for both polarities. -/

namespace Goldbach

open Finset
open SieveRangeShell (full_grid_parseval)
open SieveRangeGap (log_X_le_L)
open scoped Classical

noncomputable section

namespace Ds4Signs

/-- Parseval and a pointwise bound `|W| ≤ 16000 log x` on a support of at most `X` integers. -/
lemma weight_norm_aux (W : DSWeight) (plus : Bool) (X : ℕ) (hX : 1 ≤ X)
    (hsupp : ∀ n, n ∉ dsIv plus X → W X n = 0)
    (hbound : ∀ n, |W X n| ≤ 16000 * Real.log (x X)) :
    gridMean (P X) (grid (P X)) (dsWhat W X) ≤ 16000 ^ 2 * x X * L X ^ 2 := by
  have hIY : dsIv plus X ⊆ Icc 1 (Y X) := by
    intro n hn
    have h := mem_Ioc.mp hn
    cases plus <;> simp only [dsLo, dsHi, Bool.false_eq_true, if_false, if_true] at h <;>
      exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩
  have hCardN : (dsIv plus X).card ≤ X := by
    rw [dsIv, Nat.card_Ioc]
    cases plus <;> simp only [dsLo, dsHi, Bool.false_eq_true, if_false, if_true] <;> omega
  have hCard : ((dsIv plus X).card : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hCardN
  unfold dsWhat
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖dsWC W X n‖ ^ 2 := full_grid_parseval X _
    _ = ∑ n ∈ dsIv plus X, ‖dsWC W X n‖ ^ 2 :=
      (sum_subset hIY (fun n _ hn => by simp [dsWC, hsupp n hn])).symm
    _ ≤ ∑ _n ∈ dsIv plus X, (16000 * L X) ^ 2 := by
      refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [dsWC, Complex.norm_real, Real.norm_eq_abs]
      exact (hbound n).trans (mul_le_mul_of_nonneg_left (log_X_le_L hX) (by norm_num))
    _ = ((dsIv plus X).card : ℝ) * (16000 * L X) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ x X * (16000 * L X) ^ 2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
    _ = _ := by ring

end Ds4Signs

open Ds4Signs

/-- Parseval and the pointwise bound `|W| ≤ 16000 log x`, both polarities. -/
theorem ds4_weight_norm_of : ds4_weight_norm := by
  intro τ
  constructor
  · intro hS
    obtain ⟨X₁, hX₁, h⟩ := hS
    refine ⟨16000 ^ 2, by norm_num, X₁, hX₁, fun X hX => ?_⟩
    exact weight_norm_aux (ds4W τ false) false X (by omega) (fun n => (h X hX n).1)
      (fun n => (h X hX n).2.1)
  · intro hS
    obtain ⟨X₁, hX₁, h⟩ := hS
    refine ⟨16000 ^ 2, by norm_num, X₁, hX₁, fun X hX => ?_⟩
    refine weight_norm_aux (ds4W τ true) true X (by omega) (fun n => (h X hX n).1) (fun n => ?_)
    have h0 := (h X hX n).2.1
    have h1 := (h X hX n).2.2.1
    rw [abs_of_nonneg h0]
    exact h1

end
end Goldbach
