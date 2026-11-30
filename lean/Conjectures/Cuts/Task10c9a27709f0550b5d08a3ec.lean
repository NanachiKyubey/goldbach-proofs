import Mathlib

namespace Conjectures.Cuts.Task10c9a27709f0550b5d08a3ec_aux

/-- The window `(x2, 51 * x2 / 50)` of the cut is bounded by `1000`, so the existential
threshold `x1` of the statement can be taken above the cap. -/
theorem vacuous_above_cap (x1 x2 : ℕ) (h1 : x1 ≤ x2) (h2 : x2 ≤ 1000) : x1 ≤ 1000 :=
  le_trans h1 h2

end Conjectures.Cuts.Task10c9a27709f0550b5d08a3ec_aux

theorem Conjectures.Cuts.Task10c9a27709f0550b5d08a3ec :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → (1 / 10 : ℝ) * ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x5 ∈ Finset.range ((2 : ℕ) * x2 + (1 : ℕ)) | x2 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x2 ∧ Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card := by
  refine ⟨1001, ?_⟩
  intro x2 h1 h2
  omega
