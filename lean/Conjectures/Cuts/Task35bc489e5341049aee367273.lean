import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

theorem Conjectures.Cuts.Task35bc489e5341049aee367273 : (∀ (x1 x2 : ℕ), (1 : ℕ) ≤ x1 → x1 < x2 → (100 : ℕ) * x2 ≤ (101 : ℕ) * x1 → x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) ∧ x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1) := by
  intro x1 x2 h1 h2 h3
  refine ⟨Finset.mem_range.mpr (by omega), h2, by omega⟩
