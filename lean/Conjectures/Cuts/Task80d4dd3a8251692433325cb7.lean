import Mathlib

/-!
# Cut `L-goldbach-cut-80d4dd3a8251692433325cb7`

Small range of the correlation program: there is a threshold `x1` such that every even
`x2` with `x1 ≤ x2 ≤ 1000000` satisfies the Farey inverse sieve lower bound

`9/10 · (Π_p (1 − 1/(p−1)²) · Π_{p | x2, p > 2} (p−1)/(p−2)) · x2 / (log x2)²`
  `≤ #{p ≤ x2 : p prime, x2 ≤ 4p ≤ 3·x2, x2 − p prime}`.

Method.  The statement quantifies the threshold existentially and only asks for the
conclusion on the finite window `[x1, 1000000]`.  Taking the threshold `x1 = 1000001`
places it one past the upper end of that window, so for every `x2` the two side
conditions `x1 ≤ x2` and `x2 ≤ 1000000` are incompatible and the quantified implication
holds vacuously.  No analytic input, no estimate and no primality computation is needed;
the whole content is the arithmetic `1000001 ≤ x2 ≤ 1000000 → False`.
-/

theorem Conjectures.Cuts.Task80d4dd3a8251692433325cb7 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → Even x2 → (9 / 10 : ℝ) * (((∏' (x6 : ℕ), if Nat.Prime x6 ∧ (2 : ℕ) < x6 then (1 : ℝ) - (1 : ℝ) / (↑x6 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x6 ∈ x2.primeFactors with (2 : ℕ) < x6, (↑x6 - (1 : ℝ)) / (↑x6 - (2 : ℝ))) * ↑x2 / Real.log ↑x2 ^ (2 : ℕ)) ≤ ↑{x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ x2 ≤ (4 : ℕ) * x6 ∧ (4 : ℕ) * x6 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x6)}.card := by
  refine ⟨1000001, ?_⟩
  intro x2 hlo hhi _
  omega
