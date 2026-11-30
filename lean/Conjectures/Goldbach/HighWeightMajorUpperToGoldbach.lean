import Mathlib
import Conjectures.Goldbach.MinorBilinearSupport
import Conjectures.Goldbach.WeightArcSplit
import Conjectures.Goldbach.LogCorrelationIff

open Conjectures.Goldbach.MinorBilinearSupport_aux

namespace Conjectures.Goldbach.HighWeightMajorUpperToGoldbach_aux

/-- The minor arc of `WeightArcSplit` at a weight `u` is the bilinear form of `MinorBilinearSupport`. -/
lemma minorU_eq_bilin (n : ℕ) (u : ℕ → ℝ) :
    Conjectures.Goldbach.WeightArcSplit_aux.minorU n u = bilin n u u := by
  have h1 : Conjectures.Goldbach.WeightArcSplit_aux.minorU n u =
      intervalIntegral
        (fun t => (arcs n)ᶜ.indicator (Conjectures.Goldbach.WeightArcSplit_aux.fU n u) t)
        (0 : ℝ) 1 MeasureTheory.volume := rfl
  rw [h1]
  unfold bilin
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  by_cases ht : t ∈ (arcs n)ᶜ
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    unfold Conjectures.Goldbach.WeightArcSplit_aux.fU
    rw [pow_two]
    rfl
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]

/-- The major arc of `WeightArcSplit` at a weight `u` in product form. -/
lemma majorU_eq (n : ℕ) (u : ℕ → ℝ) :
    Conjectures.Goldbach.WeightArcSplit_aux.majorU n u =
      intervalIntegral
        (fun t => (arcs n).indicator (fun s => S n u s * S n u s * E (-(n : ℝ) * s)) t)
        (0 : ℝ) 1 MeasureTheory.volume := by
  have h1 : Conjectures.Goldbach.WeightArcSplit_aux.majorU n u =
      intervalIntegral
        (fun t => (arcs n).indicator (Conjectures.Goldbach.WeightArcSplit_aux.fU n u) t)
        (0 : ℝ) 1 MeasureTheory.volume := rfl
  rw [h1]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  by_cases ht : t ∈ arcs n
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    unfold Conjectures.Goldbach.WeightArcSplit_aux.fU
    rw [pow_two]
    rfl
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]

end Conjectures.Goldbach.HighWeightMajorUpperToGoldbach_aux

/-- Per-target reduction: a major-arc floor for the prime weight, a major-arc upper bound for the
high part above a cutoff `K`, and the explicit low-part budget of `MinorBilinearSupport` small enough
together give a prime pair at `n`. -/
theorem Conjectures.Goldbach.HighWeightMajorUpperToGoldbach
    (n K : ℕ) (c : ℝ) (hn : 1 ≤ n) (hK : K ≤ n) (hc : 0 < c)
    (hmaj : c * (n : ℝ) ≤
      (intervalIntegral
        (fun t => (arcs n).indicator (fun u => S n w u * S n w u * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume).re)
    (hhigh : (intervalIntegral
        (fun t => (arcs n).indicator (fun u => S n (rest K) u * S n (rest K) u * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume).re ≤
      Finset.sum (Finset.range (n + 1)) (fun k => rest K k * rest K (n - k)) + c / 2 * (n : ℝ))
    (hbudget : ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 +
      2 * (Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2)) ≤ c / 4 * (n : ℝ)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  have hhigh' : (Conjectures.Goldbach.WeightArcSplit_aux.majorU n (rest K)).re ≤
      Conjectures.Goldbach.WeightArcSplit_aux.conv (rest K) (rest K) n + c / 2 * (n : ℝ) := by
    rw [Conjectures.Goldbach.HighWeightMajorUpperToGoldbach_aux.majorU_eq n (rest K)]
    exact hhigh
  have hper := (Conjectures.Goldbach.WeightArcSplit_aux.per_n n (rest K) (c / 2)).mpr hhigh'
  rw [Conjectures.Goldbach.HighWeightMajorUpperToGoldbach_aux.minorU_eq_bilin n (rest K)] at hper
  have hself := re_bilin_self_ge n K hn hK
  have hmin : -(c / 2 * (n : ℝ)) - c / 4 * (n : ℝ) ≤ (bilin n w w).re := by
    linarith
  have hmaj' : c * (n : ℝ) ≤ (Conjectures.Goldbach.WeightArcSplit_aux.majorU n w).re := by
    rw [Conjectures.Goldbach.HighWeightMajorUpperToGoldbach_aux.majorU_eq n w]
    exact hmaj
  have hcoef := Conjectures.Goldbach.WeightArcSplit_aux.re_major_add_minor n w
  rw [Conjectures.Goldbach.HighWeightMajorUpperToGoldbach_aux.minorU_eq_bilin n w] at hcoef
  have hcoef' : (Conjectures.Goldbach.WeightArcSplit_aux.majorU n w).re + (bilin n w w).re =
      Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) := hcoef
  have hnpos : 0 < (n : ℝ) := by
    have hnat : 0 < n := by omega
    exact_mod_cast hnat
  have hpos : 0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) := by
    nlinarith
  exact (Conjectures.Goldbach.LogCorrelationIff n).mp hpos
