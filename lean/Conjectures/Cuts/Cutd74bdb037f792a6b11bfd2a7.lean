import Mathlib

/-!
Cut of `L-goldbach-rh-schoenfeld-pi-assembly` (Schoenfeld's prime-counting bound under RH).

The parent claim asks, under the Mathlib-only GRH hypothesis, for
`|π(x) - (Li(x) + li(2))| ≤ √x log x / (8π)` for every `x ≥ 2657`.

Two independent closed premises are enough:

* child 1: the **finite segment** `[2657, 4·10^18]`. This is a numerical
  verification: on a compact range the prime counting function can be
  tabulated, so the segment is attackable by certified computation alone,
  with no analytic input.
* child 2: the **analytic tail** `x ≥ 4·10^18`. There the sharp theta bound
  under RH (namely `|θ(t) - t| ≤ √t log t / (16π)`, obtained from the zero
  sum without the extra log factor of the crude Schoenfeld-psi estimate)
  feeds the Abel conversion and lands strictly inside the target constant.

Splitting at `4·10^18` separates the two genuinely different techniques
(computation vs. complex analysis), and neither half is the whole problem.
-/

theorem Conjectures.Cuts.Cutd74bdb037f792a6b11bfd2a7
    (h₁ : ∀ x : ℝ, 2657 ≤ x → x ≤ 4 * (10 : ℝ) ^ 18 →
      |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) -
        ((∫ t in (2 : ℝ)..x, 1 / Real.log t) +
          (Real.eulerMascheroniConstant + Real.log (Real.log 2) +
            ∑' k : ℕ, (Real.log 2) ^ (k + 1) /
              (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))))| ≤
        Real.sqrt x * Real.log x / (8 * Real.pi))
    (h₂ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ x : ℝ, 4 * (10 : ℝ) ^ 18 ≤ x →
      |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) -
        ((∫ t in (2 : ℝ)..x, 1 / Real.log t) +
          (Real.eulerMascheroniConstant + Real.log (Real.log 2) +
            ∑' k : ℕ, (Real.log 2) ^ (k + 1) /
              (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))))| ≤
        Real.sqrt x * Real.log x / (8 * Real.pi)) :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) +
        ∑' k : ℕ, (Real.log 2) ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ));
      ∀ x : ℝ, 2657 ≤ x →
      |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) -
        ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2)| ≤
        Real.sqrt x * Real.log x / (8 * Real.pi)) := by
  intro HGRH
  dsimp only
  intro x hx
  by_cases hcut : x ≤ 4 * (10 : ℝ) ^ 18
  · exact h₁ x hx hcut
  · exact h₂ HGRH x (le_of_lt (lt_of_not_ge hcut))
