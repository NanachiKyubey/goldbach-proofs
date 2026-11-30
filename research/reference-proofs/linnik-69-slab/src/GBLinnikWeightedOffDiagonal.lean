import GBLinnikWeightedDiagonal

open Finset Real
noncomputable section
namespace GBLinnikWeightedOffDiagonal
open GBLinnikWeightedCorrelation GBLinnikWeightedDiagonal
open GBLinnikMajorAnalyticCompactOddFrozen GBLinnikPrimePower

def taper (N h n : ℕ) : ℝ :=
  (GBLinnikSelbergMellinIBP.f ((h:ℝ)/N) ((n:ℝ)/N)).re

theorem taper_eq (N h n : ℕ) :
    taper N h n = Real.sin (π*(n:ℝ)/N)^2 * Real.sin (π*((n+h:ℕ):ℝ)/N)^2 := by
  unfold taper GBLinnikSelbergMellinIBP.f
  rw [Complex.ofReal_re, Nat.cast_add]
  rw [show π*((n:ℝ)/N) = π*(n:ℝ)/N by ring,
      show π*((n:ℝ)/N+(h:ℝ)/N) = π*((n:ℝ)+h)/N by ring]

theorem taper_range (N h n : ℕ) : 0≤taper N h n ∧ taper N h n≤1 := by
  rw [taper_eq]
  refine ⟨by positivity,?_⟩
  have h (x : ℝ) : Real.sin x ^ 2 ≤ 1 := by
    have a := abs_sin_le_one x
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) a 2
  simpa using mul_le_mul (h _) (h _) (sq_nonneg _) zero_le_one

theorem coeff_product (N h n : ℕ) :
    coeff N (n+h)*coeff N n =
    (oddPrimeLog (n+h)*oddPrimeLog n)*taper N h n := by
  rw [taper_eq]
  unfold coeff
  ring

/-- This bound transfers a pointwise sieve majorant of large ordered prime
pairs to the actual sine-weighted correlation. Small n are charged at most
z copies of log² N. No assumption on a prime as the lower endpoint is
necessary in the small-n bound. -/
theorem corr_le_sieve (N h z : ℕ) (w : ℕ→ℝ)
    (hw : ∀ n, 0≤w n)
    (hwLarge : ∀ n∈support N, n+h∈support N →
      z≤n → n.Prime → (n+h).Prime → 1≤w n) :
    corr N h ≤ (Real.log N)^2 *
      ((∑ n ∈ support N, if n+h∈support N then w n*taper N h n else 0)+z) := by
  unfold corr
  have hL := Real.log_natCast_nonneg N
  let C := (Real.log N)^2
  let F := fun n : ℕ => if n+h∈support N then w n*taper N h n else 0
  let A := fun n : ℕ => if n<z then (1:ℝ) else 0
  have hA : (∑ n ∈ support N, A n) ≤ z := by
    unfold A
    rw [← Finset.sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    have ha : ((support N).filter (· < z)).card ≤ z := by
      simpa only [card_range] using Finset.card_le_card
         (show (support N).filter (· < z) ⊆ range z from fun n hn => mem_range.2 (mem_filter.mp hn).2)
    exact_mod_cast ha
  calc
    _ ≤ ∑ n ∈ support N, C*(F n+A n) := by
      apply sum_le_sum
      intro n hn
      have ht := taper_range N h n
      have hC : 0≤C := sq_nonneg _
      by_cases hs : n+h∈support N
      · simp only [F, if_pos hs, coeff_product]
        have hP : oddPrimeLog (n+h)*oddPrimeLog n ≤ C := by
          unfold C
          rw [pow_two]
          exact mul_le_mul (oddPrimeLog_le_log hs) (oddPrimeLog_le_log hn)
            (oddPrimeLog_nonneg n) hL
        by_cases hz : n<z
        · simp only [A, if_pos hz]
          have hPt := mul_le_mul hP ht.2 ht.1 hC
          nlinarith only [hPt,mul_nonneg hC (mul_nonneg (hw n) ht.1)]
        · simp only [A, if_neg hz,add_zero]
          by_cases hPrime : n.Prime ∧ (n+h).Prime
          · have ha := hwLarge n hn hs (by omega) hPrime.1 hPrime.2
            have hF := mul_le_mul_of_nonneg_right ha ht.1
            simp only [one_mul] at hF
            exact mul_le_mul hP hF ht.1 hC
          · have hZero : oddPrimeLog (n+h)*oddPrimeLog n=0 := by
              unfold oddPrimeLog primeLog
              push Not at hPrime
              by_cases hp : n.Prime
              · simp [hPrime hp]
              · simp [hp]
            rw [hZero,zero_mul]
            exact mul_nonneg hC (mul_nonneg (hw n) ht.1)
      · simp only [F, if_neg hs, zero_add]
        unfold A
        split <;> positivity
    _ = C*((∑ n ∈ support N, F n) + ∑ n ∈ support N, A n) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hA _) (sq_nonneg _)

#print axioms corr_le_sieve
end GBLinnikWeightedOffDiagonal
