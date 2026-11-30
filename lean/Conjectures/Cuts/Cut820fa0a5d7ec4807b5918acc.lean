import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

-- child 1 zh: 任意实权函数的带上截断偶数区间求和，等于半尺度闭区间上在二倍指标处的求和。
-- child 1 en: For every real weight, an upper-truncated sum on even interval indices equals a sum on the exact half-scale interval.
-- child 2 zh: 以位移二倍换元后，在半尺度精确区间上使用模十五均值，保留原 n/4608 的带符号预算。
-- child 2 en: After doubling the lag index, the exact half-scale interval with the mod-fifteen mean retains the original signed n/4608 budget.

theorem Conjectures.Cuts.Cut820fa0a5d7ec4807b5918acc
    (h_reindex : ∀ (a b c : ℕ) (f : ℕ → ℝ),
      (∑ h ∈ (Finset.Icc a b).filter (fun h => Even h), if h ≤ c then f h else 0) =
        ∑ k ∈ Finset.Icc ((a + 1) / 2) ((min b c) / 2), f (2 * k))
    (h_analytic : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have rho15 : ℕ → ℝ := fun k => ((15 / 32 : ℝ) * (if (3 : ℕ) ∣ k then (2 : ℝ) else 1)) * (if (5 : ℕ) ∣ k then (4 : ℝ) else 3); ∃ (N : ℕ), ∀ n ≥ N, Even n → (2 : ℝ) * (∑ k ∈ Finset.Icc ((x6 n ^ 2 + 2) / 2) (n.sqrt / 2), (x10 n (2 * k) (x5 n) - (↑(n + 1 - 2 * k) : ℝ) * rho15 k) * x9 n (2 * k)) ≤ (↑n : ℝ) / 4608) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13 with Even x16, if x16 ≤ x13.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (4608 : ℝ)) := by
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
  let rho15 : ℕ → ℝ := fun k => ((15 / 32 : ℝ) * (if (3 : ℕ) ∣ k then (2 : ℝ) else 1)) * (if (5 : ℕ) ∣ k then (4 : ℝ) else 3)
  let term (n h : ℕ) : ℝ :=
    (x10 n h (x5 n) - (↑(n + 1 - h) : ℝ) * x11 h) * x9 n h
  have hmean (k : ℕ) : x11 (2 * k) = rho15 k := by
    have htwo : (2 : ℕ) ∣ 2 * k := ⟨k, rfl⟩
    have hthree : (3 : ℕ) ∣ 2 * k ↔ (3 : ℕ) ∣ k :=
      (by decide : Nat.Coprime 3 2).dvd_mul_left
    have hfive : (5 : ℕ) ∣ 2 * k ↔ (5 : ℕ) ∣ k :=
      (by decide : Nat.Coprime 5 2).dvd_mul_left
    dsimp only [x11, rho15]
    rw [if_pos htwo]
    simp only [hthree, hfive]
  have he : ∃ (N : ℕ), ∀ n ≥ N, Even n →
      (2 : ℝ) * (∑ k ∈ Finset.Icc ((x6 n ^ 2 + 2) / 2) (n.sqrt / 2),
        (x10 n (2 * k) (x5 n) - (↑(n + 1 - 2 * k) : ℝ) * rho15 k) * x9 n (2 * k))
          ≤ (↑n : ℝ) / 4608 := h_analytic
  change ∃ (N : ℕ), ∀ n ≥ N, Even n →
    (2 : ℝ) * (∑ h ∈ (Finset.Icc (x6 n ^ 2 + 1) n).filter (fun h => Even h),
      if h ≤ n.sqrt then term n h else 0) ≤ (↑n : ℝ) / 4608
  obtain ⟨N, hN⟩ := he
  refine ⟨N, ?_⟩
  intro n hn hnEven
  have hs := h_reindex (x6 n ^ 2 + 1) n n.sqrt (term n)
  rw [min_eq_right (Nat.sqrt_le_self n)] at hs
  rw [hs]
  change (2 : ℝ) * (∑ k ∈ Finset.Icc ((x6 n ^ 2 + 2) / 2) (n.sqrt / 2),
    term n (2 * k)) ≤ (↑n : ℝ) / 4608
  simpa only [term, hmean] using hN n hn hnEven
