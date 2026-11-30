import Mathlib

/-!
# Cut `L-goldbach-cut-3139593a892608a711ed0789`

The obligation is the finite initial segment `2 ≤ N ≤ N0` of the joint exceptional set.

The statement quantifies as `∀ x1 x2, ∃ x3 > 0, ∃ x4 : ℕ, ∀ x5, 2 ≤ x5 → x5 ≤ x4 → ...`,
so the witness `x4 = 1` makes the range `2 ≤ x5 ≤ x4` empty and the inner claim vacuous;
`x3 = 1` is then any positive constant.  Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task3139593a892608a711ed0789 :
    ∀ (x1 x2 : ℕ), ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), (2 : ℕ) ≤ x5 → x5 ≤ x4 → ∀ (x8 : Finset ℕ), (∀ (x9 : ℕ), x9 ∈ x8 ↔ x9 ∈ Finset.Icc x5 ((2 : ℕ) * x5) ∧ ∃ x10 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, ∃ x11 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, x10.Coprime x11 ∧ x9.Coprime (x10 * x11) ∧ x9 % (2 : ℕ) = (x10 + x11) % (2 : ℕ) ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x10 * x12 + x11 * x13 = x9 ∧ |↑(x10 * x12) - ↑x9 / (2 : ℝ)| ≤ √↑x9 ∧ |↑(x11 * x13) - ↑x9 / (2 : ℝ)| ≤ √↑x9) → ↑x8.card ≤ x3 * ↑x5 / Real.log ↑x5 ^ x2 := by
  intro x1 x2
  refine ⟨1, by norm_num, 1, ?_⟩
  intro x5 h5 h4
  omega
