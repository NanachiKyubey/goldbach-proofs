import GBLinnikMajorAnalyticCompactTwins

open Finset MeasureTheory
open scoped ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactOddError
open GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactGauss
open GBLinnikFourier
noncomputable section

def oddPrimeError (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ (support N).filter Odd,
    (((Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*(Λ n:ℂ))*wave (n:ℤ) β

theorem oddPrimeError_energy {N : ℕ} (hN : 4≤N) :
    (∫ β in (0:ℝ)..1, ‖oddPrimeError N β‖^2) ≤ 1.4262 * Real.log (N:ℝ)*√(N:ℝ) := by
  unfold oddPrimeError
  rw [circle_parseval]
  have h : ∀ (n : ℕ), ‖((Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*(Λ n:ℂ)‖^2 ≤ (Λ n)^2 := by
    intro n
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact pow_le_pow_left₀ (by positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)])
      (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (Real.sin_sq_le_one _)) 2
  have hSub : (support N).filter Odd ⊆ support N := filter_subset _ _
  have hA := (sum_le_sum (fun n _ => h n)).trans
    (sum_le_sum_of_subset_of_nonneg hSub fun n _ _ => sq_nonneg (Λ n))
  have hS := hA.trans (coefficient_energy hN)
  refine hS.trans ?_
  have hLog : Real.log 4≤(1.4262:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h1 : 1≤N := by omega
  have hN' : (1:ℝ)≤N := by exact_mod_cast h1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLog (Real.log_nonneg hN')) (Real.sqrt_nonneg _)

theorem odd_error_identity (N : ℕ) (β : ℝ) :
    oddLambda N β-oddPrime N β=oddPrimeError N β := by
  classical
  rw [oddLambda_eq]
  unfold oddPrime oddPrimeError support
  simp_rw [sum_filter]
  have hS : (∑ n ∈ Ico 1 (N+1), if Odd n then sineCoeff N n*wave (n:ℤ) β else 0) =
      ∑ n ∈ range (N+1), if Odd n then sineCoeff N n*wave (n:ℤ) β else 0 := by
    apply sum_subset (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
    intro n hn hb
    have hz : n=0 := by
      have := mem_range.mp hn
      simp only [mem_Ico,not_and_or] at hb
      omega
    simp [hz]
  rw [hS,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Prime ∧ n≠2
  · have hO := h.1.odd_of_ne_two h.2
    simp [h,hO]
  · by_cases ho : Odd n
    · simp only [ho,h,if_true,if_false,sub_zero]
      by_cases hp : IsPrimePow n
      · simp [hp,sineCoeff]
      · simp [hp,sineCoeff,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
    · simp only [ho,h,if_false,sub_self]
      split_ifs <;> rfl

end
end GBLinnikMajorAnalyticCompactOddError
#print axioms GBLinnikMajorAnalyticCompactOddError.odd_error_identity
#print axioms GBLinnikMajorAnalyticCompactOddError.oddPrimeError_energy
