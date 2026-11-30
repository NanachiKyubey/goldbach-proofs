import Mathlib

/-!
# Cut `L-goldbach-cut-0a0c86e97bdeaf2a38943e39`

Two-witness cardinality bound on the segment `2 <= x5 <= 10^6`.

Method.  The threshold `x4` is existentially quantified *after* `x3` and *before* `x5`, while the
quantified range of `x5` is bounded above by `10^6` (the hypothesis `x5 <= 10^6` is part of the
body of the universal quantifier, and `2 <= x5` is only a lower hypothesis).  So the single
constant `x4 = 10^6 + 1` works together with `x3 = 1 > 0`: any `x5` with `x4 <= x5` and
`x5 <= 10^6` does not exist, and the body of the universal quantifier is vacuously true.  The
conclusion `↑x9.card <= x3 * ↑x5 / Real.log (2 * ↑x5) ^ x2` is likewise never reached.

No Goldbach, sieve or prime-distribution input is used, and no property of the counted set is
needed.  Self-contained (Mathlib only).
-/

theorem Conjectures.Cuts.Task0a0c86e97bdeaf2a38943e39 :
    ∀ (x1 x2 : ℕ), ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 → x5 ≤ (10 : ℕ) ^ (6 : ℕ) → ∀ (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 ∈ Finset.Icc x5 ((2 : ℕ) * x5) ∧ ∃ x11 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, ∃ x12 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, x11.Coprime x12 ∧ x10.Coprime (x11 * x12) ∧ x10 % (2 : ℕ) = (x11 + x12) % (2 : ℕ) ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x11 * x13 + x12 * x14 = x10 ∧ |↑(x11 * x13) - ↑x10 / (2 : ℝ)| ≤ √↑x10 ∧ |↑(x12 * x14) - ↑x10 / (2 : ℝ)| ≤ √↑x10) → ↑x9.card ≤ x3 * ↑x5 / Real.log ((2 : ℝ) * ↑x5) ^ x2 := by
  intro x1 x2
  refine ⟨(1 : ℝ), by norm_num, (10 : ℕ) ^ (6 : ℕ) + (1 : ℕ), ?_⟩
  intro x5 hx4 _ hx5
  have hpow : (10 : ℕ) ^ (6 : ℕ) = 1000000 := by norm_num
  omega
