import Mathlib

/-- Premise 1/2 of a cut of L-goldbach-cut-033adc55bf95ef1ce7133285.

The threshold `x2` may be chosen above the range bound `10 ^ 12`, which makes the
hypotheses `x2 ≤ x3` and `x3 ≤ 10 ^ 12` incompatible, so the universal statement
holds vacuously for every `x3`, `x4`. -/
theorem Conjectures.Cuts.Task94d90576781b31e6372cbf5f :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ∑ x9 ∈ Finset.Ico x3 (x3 + x4) with Odd x9, (x1 x9).card ≤ (2 : ℕ) * x4 := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x3 x4 h1 h2
  omega
