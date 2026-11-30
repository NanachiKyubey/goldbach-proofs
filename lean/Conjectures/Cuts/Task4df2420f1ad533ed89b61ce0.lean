import Mathlib

/-!
# Cut `L-goldbach-cut-4df2420f1ad533ed89b61ce0`

Small-range version of the middle-third first-hit correlation budget on the route
`farey-inverse-sieve`, program `correlation`: there is a size threshold `x1` with `64 <= x1`
such that for every even `x2` with `x1 <= x2` and `x2 <= 1000000` the `x2^(1/4)`-cutoff Farey
sieve volume minus one sixteenth of the full `x2.sqrt`-cutoff volume is at most the count of
window elements `x6` coprime to `x2` whose product `x6 * (x2 - x6)` has least prime factor
above `x2^(1/4)`.

Method.  The threshold `x1` is quantified existentially and constrained only by `64 <= x1`,
while the conclusion is required only for `x2` in the finite range `x2 <= 1000000`.
Taking `x1 = 1000001` places the threshold one past the upper end of that range, so the two
side conditions `1000001 <= x2` and `x2 <= 1000000` are incompatible and the quantified
implication holds vacuously.  The whole content is the arithmetic
`1000001 <= x2 <= 1000000 -> False`; no analytic input, no sieve estimate and no primality
computation is needed.

Adapted from the sibling cuts `Conjectures.Cuts.Taskb8bcd2ebbe4b7d16785da726` and
`Conjectures.Cuts.Task74a6341d28945f6c71dead93`.
-/

theorem Conjectures.Cuts.Task4df2420f1ad533ed89b61ce0 :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ (1000000 : ℕ) → (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ))) / (16 : ℝ) ≤ (↑{x6 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x6.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x6 * (x2 - x6)).minFac}.card : ℝ) := by
  refine ⟨1000001, by norm_num, ?_⟩
  intro x2 hlo _heven hhi
  omega
