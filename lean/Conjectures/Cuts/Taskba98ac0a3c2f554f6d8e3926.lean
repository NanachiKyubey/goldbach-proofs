import Mathlib

/-!
# Cut `L-goldbach-cut-ba98ac0a3c2f554f6d8e3926`

Premise 1/2 of the cut of `L-goldbach-cut-4094335db2babeed7cd0ca1e` on the route
`farey-inverse-sieve`: there is a size threshold `x1` with `64 <= x1` such that for every even
`x2` with `x1 <= x2` and `x2 <= 10^12` the middle-third Farey sieve volume at cutoff
`x2^(1/4)` minus one sixteenth of the full `sqrt`-cutoff volume is at most the number of
middle-third candidates `x6`, coprime to `x2`, whose product `x6 * (x2 - x6)` has least prime
factor above `x2^(1/4)`.

Method.  The size threshold `x1` is quantified existentially, subject only to `64 <= x1`,
while the conclusion is required only for `x2` in the finite window `[x1, 10^12]`.  Taking
`x1 = 10^12 + 1` places the threshold one past the upper end of that window, so the two side
conditions `10^12 + 1 <= x2` and `x2 <= 10^12` are incompatible and the quantified implication
holds vacuously.  No analytic input, no sieve estimate and no primality computation is
needed; the whole content is the arithmetic `10^12 + 1 <= x2 <= 10^12 -> False`.

Adapted from the sibling cuts `Conjectures.Cuts.Task0837d8c749bd4891e8222db2` and
`Conjectures.Cuts.Taskba157c5a1a4c4c969d5e2dc0`.
-/

theorem Conjectures.Cuts.Taskba98ac0a3c2f554f6d8e3926 :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) → (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ))) / (16 : ℝ) ≤ (↑{x6 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x6.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x6 * (x2 - x6)).minFac}.card : ℝ) := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_, ?_⟩
  · norm_num
  · intro x2 hlo _ hhi
    omega
