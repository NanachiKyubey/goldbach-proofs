import Mathlib

/-!
# Cut `L-goldbach-cut-4815bc91badae67839a66ceb`

Premise 1/2 of the cut `L-goldbach-cut-c106d5542170955c4df9f75f` on the route
`farey-inverse-sieve`, program `correlation`: the small-range version of the middle-third
first-hit correlation budget, comparing the positive part of the excess of the count of window
elements `x7` with `x7` coprime to `x2` and least prime factor of `x7 * (x2 - x7)` equal to
`x6` over the two Farey sieve volumes with cutoffs `x6 - 1` and `x6`, summed over the primes
`x6` in the band `(x2^(1/3), x2^(5/12)]` and at most `x2.sqrt`, against `9/40` of the full
`x2.sqrt`-cutoff volume.

Method.  The threshold `x1` is quantified existentially and constrained only by `64 <= x1`,
while the conclusion is required only for `x2` in the finite range `x2 <= 128`.  Taking
`x1 = 129` places the threshold one past the upper end of that range, so the two side
conditions `129 <= x2` and `x2 <= 128` are incompatible and the quantified implication holds
vacuously.  The whole content is the arithmetic `129 <= x2 <= 128 -> False`; no analytic
input, no sieve estimate and no primality computation is needed.

Adapted from the sibling cuts `Conjectures.Cuts.Task06c941ef02b5a7d7ccae7a0e`,
`Conjectures.Cuts.Task74a6341d28945f6c71dead93` and
`Conjectures.Cuts.Taskb8bcd2ebbe4b7d16785da726`.
-/

theorem Conjectures.Cuts.Task4815bc91badae67839a66ceb :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ (128 : ℕ) → ∑ x6 ∈ {x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x6} with x6 ≤ ⌊(↑x2 : ℝ) ^ (5 / 12 : ℝ)⌋₊, Max.max (0 : ℝ) ((↑{x7 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x7.Coprime x2 ∧ (x7 * (x2 - x7)).minFac = x6}.card : ℝ) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x7 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) (x6 - (1 : ℕ))) with ¬x7 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x7 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x7 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x6) with ¬x7 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x7 : ℝ)))) ≤ (9 / 40 : ℝ) * ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ))) := by
  refine ⟨129, by decide, ?_⟩
  intro x2 hlo _heven hhi
  omega
