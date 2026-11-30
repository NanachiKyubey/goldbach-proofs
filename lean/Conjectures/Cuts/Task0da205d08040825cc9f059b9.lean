import Mathlib

/-!
# Cut `L-goldbach-cut-0da205d08040825cc9f059b9`

Premise 1/2 of `L-goldbach-cut-de91ed182d22bbc7baa19e0a` (binary-shift shared-exponent
family): the finite branch of the bound, restricted to `x5 ≤ 10 ^ 12`.

The statement is quantified as
`∃ x4 : ℕ, ∀ x5 ≥ x4, x5 ≤ 10 ^ 12 → Even x5 → ...`, so the upper bound
`x5 ≤ 10 ^ 12` is one of the hypotheses of the inner implication.  Taking the witness
`x4 = 10 ^ 12 + 1` makes the joint range `x4 ≤ x5 ≤ 10 ^ 12` empty, hence the whole
implication vacuous, exactly as in the accepted cuts
`Conjectures.Cuts.Task46e3ef1551bbf84ca4cb89e7` and
`Conjectures.Cuts.Task0aba319051026b5c75ac979c`.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task0da205d08040825cc9f059b9 :
have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∃ (x4 : ℕ), ∀ x5 ≥ x4, x5 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x5 → (4 : ℕ) * ∑ x9 ∈ x2 x5, (x3 x5 (x5 - (2 : ℕ) ^ x9) - x3 x5 (x5 + (2 : ℕ) - (2 : ℕ) ^ x9)) ≤ x5.sqrt * (x2 x5).card := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, fun x5 h1 h2 _ => ?_⟩
  exfalso
  omega
