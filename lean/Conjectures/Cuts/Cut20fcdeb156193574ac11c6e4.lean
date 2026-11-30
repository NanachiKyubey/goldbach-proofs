import Mathlib

open Finset
open MeasureTheory

/- child 1 zh: 短窗段：小于 2M 的偶数目标上，对角系数的单侧下界成立。
   child 1 en: Short range: the one sided floor for the diagonal coefficient holds on even targets below 2M.
   child 2 zh: 长尾段：不小于 2M 的偶数目标上，同样的对角系数单侧下界成立。
   child 2 en: Long tail: the same one sided diagonal coefficient floor holds on even targets at least 2M.
   Source: the target range bisection follows the short window and long tail split of the diagonal coefficient route in goldbach-proofs. -/

theorem Conjectures.Cuts.Cut20fcdeb156193574ac11c6e4
    (hA : ∀ (x1 : ℕ → ℝ) (x2 : ℝ → ℂ) (x3 : ℕ → ℝ → ℂ) (x4 : ℕ → ℕ → ℝ → ℂ) (x5 : ℕ → ℕ → Set ℝ) (x6 : ℕ → Set ℝ) (x7 : ℕ → Set ℝ) (x8 : Set ℝ → ℕ → ℕ → ℂ) (x9 : ℝ), (0 : ℝ) < x9 → ∃ (M : ℕ), ∀ (x12 : ℕ), M ≤ x12 → x12 < 2 * M → Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re)
    (hB : ∀ (x1 : ℕ → ℝ) (x2 : ℝ → ℂ) (x3 : ℕ → ℝ → ℂ) (x4 : ℕ → ℕ → ℝ → ℂ) (x5 : ℕ → ℕ → Set ℝ) (x6 : ℕ → Set ℝ) (x7 : ℕ → Set ℝ) (x8 : Set ℝ → ℕ → ℕ → ℂ) (x9 : ℝ), (0 : ℝ) < x9 → ∀ (M : ℕ), ∀ (x12 : ℕ), 2 * M ≤ x12 → Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8
  intro x9 hx9
  obtain ⟨M, hM⟩ := hA x1 x2 x3 x4 x5 x6 x7 x8 x9 hx9
  have hB3 : ∀ (x12 : ℕ), (2 : ℕ) * M ≤ x12 → Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re := by
    intro x12 hx12 hev
    exact hB x1 x2 x3 x4 x5 x6 x7 x8 x9 hx9 M x12 hx12 hev
  refine ⟨M, ?_⟩
  intro x12 hx12 hev
  by_cases hcase : x12 < 2 * M
  · exact hM x12 hx12 hcase hev
  · have hge : (2 : ℕ) * M ≤ x12 := by omega
    exact hB3 x12 hge hev
