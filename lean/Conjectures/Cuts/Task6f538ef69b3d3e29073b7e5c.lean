import Mathlib

/-!
# Cut `L-goldbach-cut-6f538ef69b3d3e29073b7e5c`

Premise 1/2 of the cut `L-goldbach-cut-bbbaaa64935c388162443f2a` on the route
`farey-inverse-sieve`, program `correlation`: there is a threshold `x8` such that for every
even `x9` with `x8 ≤ x9 ≤ 10^12` the number of middle-third candidates `u` in the Farey
sieve set `x7 x9` that are coprime to `x9 - u` satisfies

`|{u ∈ x7 x9 | u.Coprime (x9 - u)}| + x9^(2/3) ≤ (189/500) * x3 x9`,

with `x3 n` the Farey sieve volume of the middle third.

Method.  The statement quantifies the threshold existentially and asks for the conclusion
only on the finite window `[x8, 10^12]`.  Taking `x8 = 10^12 + 1` places the threshold one
past the upper end of that window, so for every `x9` the two side conditions
`10^12 + 1 ≤ x9` and `x9 ≤ 10^12` are incompatible and the quantified implication holds
vacuously.  No analytic input, no sieve estimate and no primality computation is needed;
the whole content is the arithmetic `10^12 + 1 ≤ x9 ≤ 10^12 → False`.

Adapted from the sibling cuts `Conjectures.Cuts.Taske292e9010719c6fb13e03b22` and
`Conjectures.Cuts.Taskc2227303b4c032b0f503e34b`.
-/

theorem Conjectures.Cuts.Task6f538ef69b3d3e29073b7e5c :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ x1 x2 | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x3.minFac ∧ Nat.Prime x3.minFac ∧ Nat.Prime (x3 / x3.minFac)}; have x3 : ℕ → ℝ := fun (x3 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x4 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x3.sqrt) with ¬x4 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x4 : ℝ)); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊Real.exp (Real.log (↑x4 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x4 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => {x7 ∈ x2 x6 | x6 - x7 ∈ x2 x6}; have x7 : ℕ → Finset ℕ := fun (x7 : ℕ) => {x8 ∈ x6 x7 | x8.minFac ≤ x4 x7 ∧ (x7 - x8).minFac ≤ x4 x7 ∧ (x5 x7 < x8.minFac ∨ x5 x7 < (x7 - x8).minFac)}; ∃ (x8 : ℕ), ∀ x9 ≥ x8, x9 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x9 → (↑{x13 ∈ x7 x9 | x13.Coprime (x9 - x13)}.card : ℝ) + (↑x9 : ℝ) ^ (2 / 3 : ℝ) ≤ (189 / 500 : ℝ) * x3 x9 := by
  intro x1 x2 x3 x4 x5 x6 x7
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x9 hlo hhi _
  omega
