import Mathlib

open scoped BigOperators
open Finset MeasureTheory

noncomputable section
namespace SmoothedPrimePower

def mode (n : ℕ) (t : ℝ) : ℂ := (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) (t : AddCircle (1 : ℝ))
def primes (N : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ (range (N + 1)).filter Nat.Prime, (Real.log n * w n : ℝ) * mode n t
def mangoldt (N : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ range (N + 1), (ArithmeticFunction.vonMangoldt n * w n : ℝ) * mode n t

theorem mode_norm (n : ℕ) (t : ℝ) : ‖mode n t‖ = 1 := by
  unfold mode
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem mode_continuous (n : ℕ) : Continuous (mode n) := by
  exact (fourier (n : ℤ) : C(AddCircle (1 : ℝ), ℂ)).continuous.comp continuous_quotient_mk'

theorem leftover_sum (N : ℕ) :
    (∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n) =
      Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter, sum_filter]
  symm
  apply sum_subset
  · intro n hn
    have := mem_Ioc.mp hn
    exact mem_range.mpr (by omega)
  · intro n hn hnot
    have hz : n = 0 := by
      have := mem_range.mp hn
      simp only [mem_Ioc, not_and, not_le] at hnot
      omega
    subst n
    simp

theorem pointwise (N : ℕ) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hN : 1 ≤ N) (t : ℝ) :
    ‖primes N w t - mangoldt N w t‖ ≤ 2 * Real.sqrt N * Real.log N := by
  let f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n * w n : ℝ) * mode n t
  have hprime : ∑ n ∈ (range (N + 1)).filter Nat.Prime, f n = primes N w t := by
    apply sum_congr rfl
    intro n hn
    simp only [f, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
  have hsum : primes N w t + ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime), f n = mangoldt N w t := by
    rw [← hprime]
    exact sum_filter_add_sum_filter_not _ _ _
  have hdiff : primes N w t - mangoldt N w t =
      -(∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime), f n) := by
    rw [← hsum]
    abel
  rw [hdiff, norm_neg]
  calc
    _ ≤ ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime), ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum
      intro n _hn
      simp only [f, norm_mul, mode_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg (hw0 n)]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw1 n)
    _ = Chebyshev.psi N - Chebyshev.theta N := leftover_sum N
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

theorem moment (N : ℕ) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hN : 1 ≤ N) :
    (∫ t in (0 : ℝ)..1, ‖primes N w t - mangoldt N w t‖^4) ≤
      16 * (N : ℝ)^2 * (Real.log N)^4 := by
  have hcP : Continuous (primes N w) := by
    apply continuous_finsetSum
    intro n _hn
    exact continuous_const.mul (mode_continuous n)
  have hcM : Continuous (mangoldt N w) := by
    apply continuous_finsetSum
    intro n _hn
    exact continuous_const.mul (mode_continuous n)
  have hc := ((hcP.sub hcM).norm).pow 4
  have hb (t : ℝ) : ‖primes N w t - mangoldt N w t‖^4 ≤
      16 * (N : ℝ)^2 * (Real.log N)^4 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (pointwise N w hw0 hw1 hN t) 4
    have hs : (Real.sqrt (N : ℝ))^4 = (N : ℝ)^2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
    simpa only [mul_pow, hs, show (2 : ℝ)^4 = 16 by norm_num] using hh
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hc.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) (fun t _ => hb t)
  simpa using hi

end SmoothedPrimePower


theorem Conjectures.Cuts.Task59f38582dd1aa552dde26a8e : (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => ((16 : ℝ) * ((↑x2 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x2 : ℝ) / (↑x1 : ℝ))).smoothTransition; have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (↑(Real.log (↑x4 : ℝ) * x1 x2 x4) : ℂ) * (fourier (↑x4 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x3 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x5 * x1 x3 x5) : ℂ) * (fourier (↑x5 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x4 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x2 x6 x8 - x3 x6 x8‖ ^ (4 : ℕ) ≤ x4 * (↑x6 : ℝ) ^ (2 : ℕ) * Real.log (↑x6 : ℝ) ^ (4 : ℕ)) := by
  intro w P L
  refine ⟨16, by norm_num, 1, ?_⟩
  intro N hN
  have hw0 (n : ℕ) : 0 ≤ w N n :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hw1 (n : ℕ) : w N n ≤ 1 := by
    have h := mul_le_mul (Real.smoothTransition.le_one (16 * ((n : ℝ) / N) - 1))
      (Real.smoothTransition.le_one (15 - 16 * ((n : ℝ) / N)))
      (Real.smoothTransition.nonneg (15 - 16 * ((n : ℝ) / N))) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [mul_one] using h
  exact SmoothedPrimePower.moment N (w N) hw0 hw1 hN
