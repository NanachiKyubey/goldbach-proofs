import Mathlib

/-- The lemma L-goldbach-cut-723312ee5446287a763a0f55 is false: `x8` is an arbitrary
function, so taking `x8 = fun _ _ _ => -1`, `x9 = 1`, `x11 = x12 = 0` (which satisfies
`2 * x11 ≤ x12` and `Even x12`) turns the conclusion into `0 ≤ -1`. -/
theorem not_task723312ee5446287a763a0f55 :
    ¬ (∀ (x1 : ℕ → ℝ) (x2 : ℝ → ℂ) (x3 : ℕ → ℝ → ℂ) (x4 : ℕ → ℕ → ℝ → ℂ)
        (x5 : ℕ → ℕ → Set ℝ) (x6 x7 : ℕ → Set ℝ) (x8 : Set ℝ → ℕ → ℕ → ℂ) (x9 : ℝ),
      (0 : ℝ) < x9 → ∀ (x11 x12 : ℕ), (2 : ℕ) * x11 ≤ x12 → Even x12 →
        -(x9 * ↑x12) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re) := by
  intro h
  have hcontra := h (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ => ∅) (fun _ => ∅) (fun _ => ∅) (fun _ _ _ => (-1 : ℂ)) 1
    (by norm_num) 0 0 (by omega) (by decide)
  norm_num at hcontra

theorem Conjectures.Cuts.Refuteaee4131cf074da1a13315de1 : ¬ (∀ (x1 : ℕ → ℝ) (x2 : ℝ → ℂ) (x3 : ℕ → ℝ → ℂ) (x4 : ℕ → ℕ → ℝ → ℂ) (x5 : ℕ → ℕ → Set ℝ) (x6 x7 : ℕ → Set ℝ) (x8 : Set ℝ → ℕ → ℕ → ℂ) (x9 : ℝ), (0 : ℝ) < x9 → ∀ (x11 x12 : ℕ), (2 : ℕ) * x11 ≤ x12 → Even x12 → -(x9 * ↑x12) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re) := by
  first
  | exact not_task723312ee5446287a763a0f55
