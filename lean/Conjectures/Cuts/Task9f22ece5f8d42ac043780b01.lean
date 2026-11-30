import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

private theorem highPrimeWeight_even (n k : ℕ) (hn : 8 ≤ n) (hk : Even k) :
    let w := fun t : ℕ => if Nat.Prime t then Real.log (t : ℝ) else 0
    w k - (if k ^ 3 ≤ n then w k else 0) = 0 := by
  dsimp only
  by_cases hpk : Nat.Prime k
  · have heq : k = 2 := by
      by_contra hne
      exact (Nat.not_even_iff_odd.mpr (hpk.odd_of_ne_two hne)) hk
    subst k
    have hc : (2 : ℕ) ^ 3 ≤ n := by norm_num; exact hn
    simp only [ite_eq_left hc, sub_self]
  · simp only [ite_eq_right hpk]
    split_ifs <;> norm_num

private theorem highPrimeWeight_odd_correlation (n h : ℕ) (hn : 8 ≤ n) (hh : ¬Even h) :
    let w := fun t : ℕ => if Nat.Prime t then Real.log (t : ℝ) else 0
    let v := fun t : ℕ => w t - (if t ^ 3 ≤ n then w t else 0)
    (∑ k ∈ Finset.range (n + 1 - h), v k * v (k + h)) = 0 := by
  dsimp only
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : Even k
  · rw [highPrimeWeight_even n k hn hk, zero_mul]
  · have hkh : Even (k + h) :=
      (Nat.not_even_iff_odd.mp hk).add_odd (Nat.not_even_iff_odd.mp hh)
    rw [highPrimeWeight_even n (k + h) hn hkh, mul_zero]

theorem Conjectures.Cuts.Task9f22ece5f8d42ac043780b01 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if ¬Even x16 then if x16 ≤ x13.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ) else (0 : ℝ)) ≤ ↑x13 / (9216 : ℝ) := by
  dsimp only
  refine ⟨8, ?_⟩
  intro n hn _
  calc
    _ = (2 : ℝ) * 0 := by
      congr 1
      apply Finset.sum_eq_zero
      intro h _
      by_cases hh : Even h
      · simp only [ite_eq_right (show ¬¬Even h from fun hne => hne hh)]
      · by_cases hs : h ≤ n.sqrt
        · have hdiv : ¬ (2 : ℕ) ∣ h := fun hd => hh (even_iff_two_dvd.mpr hd)
          simp only [ite_eq_left hh, ite_eq_left hs, ite_eq_right hdiv, mul_zero, sub_zero]
          rw [highPrimeWeight_odd_correlation n h hn hh, zero_mul]
        · simp only [ite_eq_left hh, ite_eq_right hs]
    _ ≤ (n : ℝ) / 9216 := by rw [mul_zero]; positivity
