import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Sqrt

-- child 1 zh: n 至少为八时，截去小素数后的权在任意奇数位移上的自相关恒为零。
-- child 1 en: For n at least eight, every odd-shift autocorrelation of the truncated high-prime weight vanishes.
-- child 2 zh: 中段位移只保留偶数项，原带符号超额对充分大偶数 n 至多为 n/4608。
-- child 2 en: On moderate lags restricted to even shifts, the original signed excess is eventually at most n/4608.

theorem Conjectures.Cuts.Cut2be10ce2c2a2fa8371023131
    (h_odd : let primeLog : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
    let highWeight : ℕ → ℕ → ℝ := fun n p =>
      primeLog p - (if p ^ 3 ≤ n then primeLog p else 0)
    ∀ (n : ℕ), 8 ≤ n → ∀ (h : ℕ), Odd h →
      (∑ p ∈ Finset.range (n + 1 - h), highWeight n p * highWeight n (p + h)) = 0)
    (h_even : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (N : ℕ), ∀ n ≥ N, Even n → (2 : ℝ) * (∑ h ∈ (Finset.Icc (x6 n ^ 2 + 1) n).filter (fun h => Even h), if h ≤ n.sqrt then (x10 n h (x5 n) - (↑(n + 1 - h) : ℝ) * x11 h) * x9 n h else (0 : ℝ)) ≤ (↑n : ℝ) / 4608) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x16 ≤ x13.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (4608 : ℝ)) := by
  classical
  let x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ)
  let x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ)
  let x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}
  let x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ)
  let x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6
  let x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ))
  let x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7)
  let x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}
  let x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume
  let x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11)
  let x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ)
  let term (n h : ℕ) : ℝ :=
    if h ≤ n.sqrt then (x10 n h (x5 n) - (↑(n + 1 - h) : ℝ) * x11 h) * x9 n h else 0
  have hz : ∀ (n : ℕ), 8 ≤ n → ∀ (h : ℕ), Odd h → x10 n h (x5 n) = 0 := h_odd
  have he : ∃ (N : ℕ), ∀ n ≥ N, Even n →
      (2 : ℝ) * (∑ h ∈ (Finset.Icc (x6 n ^ 2 + 1) n).filter (fun h => Even h), term n h)
        ≤ (↑n : ℝ) / 4608 := h_even
  change ∃ (N : ℕ), ∀ n ≥ N, Even n →
    (2 : ℝ) * (∑ h ∈ Finset.Icc (x6 n ^ 2 + 1) n, term n h) ≤ (↑n : ℝ) / 4608
  obtain ⟨N, hN⟩ := he
  refine ⟨max N 8, ?_⟩
  intro n hn hnEven
  have hnN : N ≤ n := le_trans (le_max_left N 8) hn
  have hn8 : 8 ≤ n := le_trans (le_max_right N 8) hn
  have hsum : (∑ h ∈ Finset.Icc (x6 n ^ 2 + 1) n, term n h) =
      ∑ h ∈ (Finset.Icc (x6 n ^ 2 + 1) n).filter (fun h => Even h), term n h := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h hh
    by_cases hhEven : Even h
    · simp only [if_pos hhEven]
    · have hhOdd : Odd h := by
        rcases Nat.even_or_odd h with heh | hoh
        · exact False.elim (hhEven heh)
        · exact hoh
      have hd : ¬ (2 : ℕ) ∣ h := by
        rintro ⟨k, hk⟩
        apply hhEven
        exact ⟨k, by simpa only [two_mul] using hk⟩
      have hm : x11 h = 0 := by
        dsimp only [x11]
        rw [if_neg hd]
      rw [if_neg hhEven]
      change (if h ≤ n.sqrt then (x10 n h (x5 n) - (↑(n + 1 - h) : ℝ) * x11 h) * x9 n h else 0) = 0
      rw [hz n hn8 h hhOdd, hm]
      simp
  rw [hsum]
  exact hN n hnN hnEven
