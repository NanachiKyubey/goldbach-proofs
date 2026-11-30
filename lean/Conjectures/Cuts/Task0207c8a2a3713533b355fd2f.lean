import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve

open scoped BigOperators
open Finset MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux

noncomputable section
namespace LowAmplitude

theorem fourier_eq_Ex (n : ℕ) (t : ℝ) :
    (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) (t : AddCircle (1 : ℝ)) = Ex ((n : ℝ) * t) := by
  rw [fourier_coe_apply]
  unfold Ex
  congr 1
  push_cast
  ring

def S (N : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ range (N + 1), ((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ) * Ex ((n : ℝ) * t)

theorem continuous_S (N : ℕ) (w : ℕ → ℝ) : Continuous (S N w) := by
  apply continuous_finsetSum
  intro n _hn
  exact continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))

theorem lambda_bound (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
  by_cases hz : n = 0
  · subst n
    simpa using Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hn))

theorem second_moment (N : ℕ) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hN : 1 ≤ N) :
    (∫ t in (0 : ℝ)..1, ‖S N w t‖^2) ≤ (Real.log 4 + 4) * N * Real.log N := by
  have hparse : (∫ t in (0 : ℝ)..1, ‖S N w t‖^2) =
      ∑ n ∈ range (N + 1), ‖((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ)‖^2 := by
    simpa only [S, zero_add] using parseval (range (N + 1))
      (fun n => ((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ)) 0
  have hsum : (∑ n ∈ range (N + 1), ArithmeticFunction.vonMangoldt n) = Chebyshev.psi N := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  rw [hparse]
  calc
    _ ≤ ∑ n ∈ range (N + 1), Real.log N * ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum
      intro n hn
      have hnN : n ≤ N := by have := mem_range.mp hn; omega
      have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hwΛ := mul_le_of_le_one_right hΛ (hw1 n)
      have hlog := lambda_bound N n hN hnN
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΛ (hw0 n))]
      calc
        _ ≤ (ArithmeticFunction.vonMangoldt n)^2 :=
          (sq_le_sq₀ (mul_nonneg hΛ (hw0 n)) hΛ).mpr hwΛ
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hlog hΛ]
    _ = Real.log N * Chebyshev.psi N := by rw [← mul_sum, hsum]
    _ ≤ Real.log N * ((Real.log 4 + 4) * N) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N))
        (Real.log_nonneg (by exact_mod_cast hN))
    _ = _ := by ring

theorem low_moment (N : ℕ) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hN : 1 ≤ N) :
    (∫ t in (0 : ℝ)..1, {u : ℝ | ‖S N w u‖ ≤ (N : ℝ)^(3 / 4 : ℝ)}.indicator
      (fun u => ‖S N w u‖^4) t) ≤ (Real.log 4 + 4) * (N : ℝ)^(5 / 2 : ℝ) * Real.log N := by
  let R := {u : ℝ | ‖S N w u‖ ≤ (N : ℝ)^(3 / 4 : ℝ)}
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc := (continuous_S N w).norm
  have hR : MeasurableSet R := (isClosed_le hc continuous_const).measurableSet
  have hfour : IntervalIntegrable (fun u => ‖S N w u‖^4) volume 0 1 :=
    (hc.pow 4).intervalIntegrable 0 1
  have hfi : IntervalIntegrable (R.indicator (fun u => ‖S N w u‖^4)) volume 0 1 :=
    ⟨hfour.1.indicator hR, hfour.2.indicator hR⟩
  have hgi : IntervalIntegrable (fun u => (N : ℝ)^(3 / 2 : ℝ) * ‖S N w u‖^2) volume 0 1 :=
    (continuous_const.mul (hc.pow 2)).intervalIntegrable 0 1
  have hpoint (t : ℝ) : R.indicator (fun u => ‖S N w u‖^4) t ≤
      (N : ℝ)^(3 / 2 : ℝ) * ‖S N w t‖^2 := by
    by_cases ht : t ∈ R
    · rw [Set.indicator_of_mem ht]
      have hh := (sq_le_sq₀ (norm_nonneg (S N w t)) (Real.rpow_nonneg hNpos.le (3/4:ℝ))).mpr ht
      rw [← Real.rpow_mul_natCast hNpos.le] at hh
      norm_num at hh
      have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖S N w t‖)
      nlinarith only [hm]
    · rw [Set.indicator_of_notMem ht]
      positivity
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    hfi hgi (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const_mul] at hi
  have hpow : (N : ℝ)^(3 / 2 : ℝ) * (N : ℝ) = (N : ℝ)^(5 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    norm_num
  calc
    _ ≤ (N : ℝ)^(3 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖S N w t‖^2) := hi
    _ ≤ (N : ℝ)^(3 / 2 : ℝ) * ((Real.log 4 + 4) * N * Real.log N) :=
      mul_le_mul_of_nonneg_left (second_moment N w hw0 hw1 hN) (Real.rpow_nonneg hNpos.le _)
    _ = _ := by
      rw [show (N : ℝ)^(3 / 2 : ℝ) * ((Real.log 4 + 4) * N * Real.log N) =
        (Real.log 4 + 4) * ((N : ℝ)^(3 / 2 : ℝ) * N) * Real.log N by ring, hpow]

end LowAmplitude


theorem Conjectures.Cuts.Task0207c8a2a3713533b355fd2f : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, intervalIntegral ({x6 : ℝ | ‖x1 x4 x6‖ ≤ (↑x4 : ℝ) ^ (3 / 4 : ℝ)}.indicator fun (x6 : ℝ) => ‖x1 x4 x6‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ x2 * (↑x4 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x4 : ℝ)) := by
  intro T
  let w : ℕ → ℕ → ℝ := fun N n =>
    (16 * ((n : ℝ) / N) - 1).smoothTransition * (15 - 16 * ((n : ℝ) / N)).smoothTransition
  have heq (N : ℕ) (t : ℝ) : T N t = LowAmplitude.S N (w N) t := by
    dsimp only [T, LowAmplitude.S, w]
    simp only [LowAmplitude.fourier_eq_Ex]
  have hC : 0 < Real.log 4 + 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  refine ⟨Real.log 4 + 4, hC, 1, ?_⟩
  intro N hN
  simp_rw [heq]
  have hw0 (n : ℕ) : 0 ≤ w N n :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hw1 (n : ℕ) : w N n ≤ 1 := by
    have h := mul_le_mul (Real.smoothTransition.le_one (16 * ((n : ℝ) / N) - 1))
      (Real.smoothTransition.le_one (15 - 16 * ((n : ℝ) / N)))
      (Real.smoothTransition.nonneg (15 - 16 * ((n : ℝ) / N))) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [mul_one] using h
  exact LowAmplitude.low_moment N (w N) hw0 hw1 hN
