import Mathlib

/-!
# Cut `L-goldbach-cut-ba157c5a1a4c4c969d5e2dc0`

Middle first-hit one-quarter terminal sieve budget on the initial segment `U <= 10^6` of the
correlation program on the route `farey-inverse-sieve`: there is an exponent threshold `x7`
with `8 <= x7` such that for every exponent `x8` with `x7 <= x8 <= 10^6` there is a size
threshold `x11` with `64 <= x11` such that for every even `x12 >= x11` the number of
middle-third candidates `u`, coprime to `x12`, whose product `u * (x12 - u)` has its least
prime factor in `(x12^(1/x8), x12^(1/3)]` is at most

`x3 x12 (x4 x12 x8) - x3 x12 (x5 x12) + x3 x12 (x6 x12) / 4`,

where `x3 n z` is the Farey sieve volume of the middle third at cutoff `z`,
`x4 n k = floor (n ^ (1/k))`, `x5 n = floor (n ^ (1/3))` and `x6 n = sqrt n`.

Method.  The exponent threshold `x7` is quantified existentially, subject only to
`8 <= x7`, while the conclusion is required only for exponents `x8` in the finite window
`[x7, 10^6]`.  Taking `x7 = 1000001` places the threshold one past the upper end of that
window, so for every `x8` the two side conditions `1000001 <= x8` and `x8 <= 1000000` are
incompatible and the quantified implication holds vacuously; the inner existential `x11` and
the universal quantifier over `x12` are then never reached.  No analytic input, no sieve
estimate and no primality computation is needed; the whole content is the arithmetic
`1000001 <= x8 <= 1000000 -> False`.

Adapted from the sibling cuts `Conjectures.Cuts.Taskc2227303b4c032b0f503e34b` and
`Conjectures.Cuts.Task9d46bc2bad4a6f993e3a86cc`.
-/

theorem Conjectures.Cuts.Taskba157c5a1a4c4c969d5e2dc0 :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); let x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => ⌊(↑x4 : ℝ) ^ ((1 : ℝ) / (↑x5 : ℝ))⌋₊; let x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := Nat.sqrt; ∃ (x7 : ℕ),   (8 : ℕ) ≤ x7 ∧     ∀ (x8 : ℕ),       x7 ≤ x8 →         x8 ≤ (10 : ℕ) ^ (6 : ℕ) →           ∃ (x11 : ℕ),             (64 : ℕ) ≤ x11 ∧               ∀ (x12 : ℕ),                 x11 ≤ x12 →                   Even x12 →                     have x15 : ℕ := {x15 ∈ x1 x12 | x15.Coprime x12 ∧ x4 x12 x8 < (x15 * (x12 - x15)).minFac ∧ (x15 * (x12 - x15)).minFac ≤ x5 x12}.card;                     (↑x15 : ℝ) ≤ x3 x12 (x4 x12 x8) - x3 x12 (x5 x12) + x3 x12 (x6 x12) / (4 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6
  refine ⟨1000001, by norm_num, ?_⟩
  intro x8 hlo hhi
  omega
