import GBLinnikWeightedEnergyCharges
import GBLinnikPrimePower
import GBLinnikSelbergMellinIBP

open Finset Real
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace GBLinnikWeightedDiagonal
open GBLinnikWeightedCorrelation GBLinnikMajorAnalyticCompactOddFrozen GBLinnikPrimePower

def vmDiagonal (N : ℕ) : ℝ :=
  ∑ n ∈ support N, Λ n * (GBLinnikSelbergMellinIBP.f 0 ((n:ℝ)/N)).re

theorem oddPrimeLog_nonneg (n : ℕ) : 0 ≤ oddPrimeLog n := by
  unfold oddPrimeLog primeLog
  split_ifs <;> simp [Real.log_natCast_nonneg]

theorem oddPrimeLog_le_vonMangoldt (n : ℕ) : oddPrimeLog n ≤ Λ n := by
  unfold oddPrimeLog primeLog
  split_ifs with h h'
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h']
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem oddPrimeLog_le_log {n N : ℕ} (h : n ∈ support N) : oddPrimeLog n ≤ Real.log N := by
  unfold oddPrimeLog primeLog
  have hn : 1 ≤ n ∧ n ≤ N := by simpa [support,Nat.lt_succ_iff] using h
  split_ifs
  · exact Real.log_natCast_nonneg N
  · apply Real.log_le_log
    · exact_mod_cast (by omega : 0<n)
    · exact_mod_cast hn.2
  · exact Real.log_natCast_nonneg N

theorem diag_le_vm (N : ℕ) : corr N 0 ≤ Real.log N * vmDiagonal N := by
  unfold corr vmDiagonal
  simp only [add_zero]
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro n hn
  rw [if_pos hn]
  have hP := mul_le_mul (oddPrimeLog_le_log hn) (oddPrimeLog_le_vonMangoldt n)
    (oddPrimeLog_nonneg n) (Real.log_natCast_nonneg N)
  have hQ := mul_le_mul_of_nonneg_right hP (show 0≤Real.sin (π*((n:ℝ)/N))^4 by positivity)
  have hf : (GBLinnikSelbergMellinIBP.f 0 ((n:ℝ)/N)).re = Real.sin (π*((n:ℝ)/N))^4 := by
    simp only [GBLinnikSelbergMellinIBP.f,add_zero,Complex.ofReal_re]
    ring
  rw [hf]
  unfold coeff
  rw [show π*(n:ℝ)/N=π*((n:ℝ)/N) by ring]
  nlinarith only [hQ]

#print axioms diag_le_vm
end GBLinnikWeightedDiagonal
