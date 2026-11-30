import Mathlib

namespace WeycherWeightedMangoldt
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (((k:ℂ)*(2*Real.pi*Complex.I))*(t:ℂ))

theorem mode_mul (k l : ℤ) (t : ℝ) : mode k t * mode l t = mode (k+l) t := by
  unfold mode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mode_mean (k : ℤ) :
    (∫ t in (0:ℝ)..1, mode k t) = (if k=0 then 1 else 0) := by
  by_cases h : k=0
  · subst k
    simp [mode]
  · have hk : (k:ℂ) ≠ 0 := by exact_mod_cast h
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold mode
    rw [integral_exp_mul_complex (mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero))]
    simp [h, Complex.exp_int_mul_two_pi_mul_I]

def series (T : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) : ℂ := ∑ p ∈ T, w p * mode p t

theorem mode_conj (k : ℤ) (t : ℝ) : conj (mode k t) = mode (-k) t := by
  unfold mode
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, map_intCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  ring

theorem series_energy (T : Finset ℕ) (w : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, ‖series T w t‖^2) = ∑ p ∈ T, ‖w p‖^2 := by
  let g (p q : ℕ) (t : ℝ) := w p * conj (w q) * mode ((p:ℤ)-q) t
  have cg (p q : ℕ) : Continuous (g p q) := by unfold g mode; fun_prop
  have prod (p q : ℕ) (t : ℝ) :
      (w p * mode p t) * (conj (w q) * mode (-(q:ℤ)) t) = g p q t := by
    dsimp [g]
    rw [sub_eq_add_neg, ←mode_mul]
    ring
  have h (t : ℝ) : ((‖series T w t‖^2:ℝ):ℂ) = ∑ p ∈ T, ∑ q ∈ T, g p q t := by
    rw [←Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    unfold series
    simp only [map_sum,map_mul,mode_conj,sum_mul,mul_sum,prod]
    exact sum_comm
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (s:=T) (fun p _ =>
    (continuous_finsetSum _ (fun q _ => cg p q)).intervalIntegrable ..)]
  push_cast
  refine sum_congr rfl fun p hp => ?_
  rw [intervalIntegral.integral_finsetSum (s:=T) (fun q _ => (cg p q).intervalIntegrable ..)]
  have ev (q : ℕ) : (∫ t in (0:ℝ)..1, g p q t) =
      if p=q then w p * conj (w q) else 0 := by
    simp [g, intervalIntegral.integral_const_mul,mode_mean,sub_eq_zero]
  simp_rw [ev]
  simp only [sum_ite_eq, ite_eq_left hp]
  rw [mul_comm, ←Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem mode_eq_fourier (k : ℤ) (t : ℝ) :
    mode k t = fourier k (t : AddCircle (1 : ℝ)) := by
  rw [mode, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  ring

theorem parseval (X : ℕ) (w : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ range (X + 1),
      w n * fourier (n : ℤ) (t : AddCircle (1 : ℝ))‖ ^ 2) =
      ∑ n ∈ range (X + 1), ‖w n‖ ^ 2 := by
  simpa only [series, mode_eq_fourier] using series_energy (range (X + 1)) w

end
end WeycherWeightedMangoldt

open Finset


private theorem lowAmp_coeff_bound (X : ℕ) (hX : 1 ≤ X) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) :
    (∑ n ∈ range (X+1), ‖((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ)‖ ^ 2) ≤
      (Real.log 4 + 4) * (X : ℝ) * Real.log (X : ℝ) := by
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  calc
    _ ≤ ∑ n ∈ range (X+1), ArithmeticFunction.vonMangoldt n * Real.log (X : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hnX : n ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hn)
      have log_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) := by
        by_cases hz : n = 0
        · simpa [hz] using hlog
        · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hnX)
      have nonneg : 0 ≤ ArithmeticFunction.vonMangoldt n * w n :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hw n).1
      have bounded : ArithmeticFunction.vonMangoldt n * w n ≤ ArithmeticFunction.vonMangoldt n :=
        mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n).2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonneg, sq]
      exact mul_le_mul bounded (bounded.trans (ArithmeticFunction.vonMangoldt_le_log.trans log_le))
        nonneg ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi X * Real.log (X : ℝ) := by
      rw [← sum_mul, Nat.range_succ_eq_Icc_zero, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)) hlog

theorem Conjectures.Cuts.Taskd9b91cc77ea743aedf9e8056 : (∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → ∀ (x3 : ℕ → ℝ), (∀ (x4 : ℕ), (0 : ℝ) ≤ x3 x4 ∧ x3 x4 ≤ (1 : ℝ)) → ∫ (x5 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x6 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x6 * x3 x6) : ℂ) * (fourier (↑x6 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x5 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))‖ ^ (2 : ℕ) ≤ (Real.log (4 : ℝ) + (4 : ℝ)) * (↑x1 : ℝ) * Real.log (↑x1 : ℝ)) := by
  intro X hX w hw
  exact (WeycherWeightedMangoldt.parseval X
    (fun n => ((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ))).le.trans
      (lowAmp_coeff_bound X hX w hw)
