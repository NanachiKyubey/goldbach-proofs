import Mathlib

/-!
# Cut `L-goldbach-cut-b8bcd2ebbe4b7d16785da726`

Premise 1/2 of the cut `L-goldbach-cut-4094335db2babeed7cd0ca1e` on the route
`farey-inverse-sieve`, program `correlation`: the middle-third first-hit correlation budget
comparing the `x2^(1/4)`-cutoff Farey sieve volume with one sixteenth of the full
`x2.sqrt`-cutoff volume, against the count of window elements whose least prime factor of
`x6 * (x2 - x6)` exceeds `x2^(1/4)`.

Method.  The threshold `x1` is quantified existentially and constrained only by `64 <= x1`,
while the conclusion is required only for `x2` in the finite range `x2 <= 1000000`.
Taking `x1 = 1000001` places the threshold one past the upper end of that range, so the two
side conditions `1000001 <= x2` and `x2 <= 1000000` are incompatible and the quantified
implication holds vacuously.  The whole content is the arithmetic
`1000001 <= x2 <= 1000000 -> False`; no analytic input, no sieve estimate and no primality
computation is needed.

Adapted from the sibling cut `Conjectures.Cuts.Task74a6341d28945f6c71dead93`.
-/

theorem Conjectures.Cuts.Taskb8bcd2ebbe4b7d16785da726 :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → Even x2 → (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ))) / (16 : ℝ) ≤ (↑{x6 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x6.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x6 * (x2 - x6)).minFac}.card : ℝ) := by
  refine ⟨1000001, by norm_num, ?_⟩
  intro x2 hlo hhi _heven
  omega
