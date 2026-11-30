import Mathlib
import Conjectures.Goldbach.MinorBilinearSupport
import Conjectures.Goldbach.ArcCoefficientSum
import Conjectures.Goldbach.LogCorrelationIff

open Conjectures.Goldbach.MinorBilinearSupport_aux

/-- Pointwise certificate: at a single target `n`, a major-arc floor `c * n` together with a
high-high minor term that beats the explicit low-part budget of the cutoff `K` yields a prime pair.
The budget is the one produced by `MinorBilinearSupport`. -/
theorem Conjectures.Goldbach.MinorMarginToGoldbach
    (n K : ℕ) (c : ℝ) (hn : 1 ≤ n) (hK : K ≤ n) (hc : 0 < c)
    (hmaj : c * (n : ℝ) ≤
      (intervalIntegral
        (fun t => (arcs n).indicator (fun u => S n w u * S n w u * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume).re)
    (hhh : ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 +
      2 * (Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2)) ≤ (bilin n (rest K) (rest K)).re) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  have hmin : 0 ≤ (bilin n w w).re := by
    have h := re_bilin_self_ge n K hn hK
    linarith
  have hmajor_eq :
      (intervalIntegral
        (fun t => (arcs n).indicator (fun u => S n w u * S n w u * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume) =
      (intervalIntegral
        (fun t => (arcs n).indicator (fun u => (S n w u) ^ 2 * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    by_cases ht : t ∈ arcs n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, pow_two]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  have hminor_eq : bilin n w w =
      (intervalIntegral
        (fun t => (arcs n)ᶜ.indicator (fun u => (S n w u) ^ 2 * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume) := by
    unfold bilin
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    by_cases ht : t ∈ (arcs n)ᶜ
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, pow_two]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  have hcoef :
      (intervalIntegral
        (fun t => (arcs n).indicator (fun u => (S n w u) ^ 2 * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume) +
      (intervalIntegral
        (fun t => (arcs n)ᶜ.indicator (fun u => (S n w u) ^ 2 * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume) =
      ((Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) : ℝ) : ℂ) :=
    Conjectures.Goldbach.ArcCoefficientSum n
  have hre := congrArg Complex.re hcoef
  rw [Complex.add_re, Complex.ofReal_re] at hre
  rw [← hmajor_eq, ← hminor_eq] at hre
  have hnpos : 0 < (n : ℝ) := by
    have hnat : 0 < n := by omega
    exact_mod_cast hnat
  have hpos : 0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) := by
    nlinarith
  exact (Conjectures.Goldbach.LogCorrelationIff n).mp hpos
