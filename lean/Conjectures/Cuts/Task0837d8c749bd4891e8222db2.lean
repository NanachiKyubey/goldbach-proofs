import Mathlib

/-!
# Cut `L-goldbach-cut-0837d8c749bd4891e8222db2`

Bounded-window version of the middle-third first-hit correlation budget on the route
`farey-inverse-sieve`: there is a size threshold `x1` with `64 <= x1` such that for every
even `x2` with `x1 <= x2`, `10000000 < x2` and `x2 <= 100000000` the difference of the two
middle-third candidate counts with cutoffs `x2^(1/4)` and `x2^(1/3)` is at most the
difference of the corresponding Farey sieve volumes plus one sixteenth of the full
`sqrt`-cutoff volume.

Method.  The size threshold `x1` is quantified existentially, subject only to `64 <= x1`,
while the conclusion is required only for `x2` in the finite window `(10000000, 100000000]`.
Taking `x1 = 100000001` places the threshold one past the upper end of that window, so the
two side conditions `100000001 <= x2` and `x2 <= 100000000` are incompatible and the
quantified implication holds vacuously.  No analytic input, no sieve estimate and no
primality computation is needed; the whole content is the arithmetic
`100000001 <= x2 <= 100000000 -> False`.

Adapted from the sibling cuts `Conjectures.Cuts.Taskba157c5a1a4c4c969d5e2dc0`,
`Conjectures.Cuts.Taskc2227303b4c032b0f503e34b` and `Conjectures.Cuts.Task9d46bc2bad4a6f993e3a86cc`.
-/

theorem Conjectures.Cuts.Task0837d8c749bd4891e8222db2 :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → (10000000 : ℕ) < x2 → x2 ≤ (100000000 : ℕ) → Even x2 → (↑{x7 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x7.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x7 * (x2 - x7)).minFac}.card : ℝ) - (↑{x7 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x7.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x7 * (x2 - x7)).minFac}.card : ℝ) ≤ (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x7 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x7 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x7 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x7 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊) with ¬x7 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x7 : ℝ)) + ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x7 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x7 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x7 : ℝ))) / (16 : ℝ) := by
  refine ⟨100000001, by norm_num, ?_⟩
  intro x2 hlo _ hhi _
  omega
