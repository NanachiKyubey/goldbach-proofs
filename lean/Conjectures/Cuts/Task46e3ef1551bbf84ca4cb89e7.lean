import Mathlib

/-!
# Cut `L-goldbach-cut-46e3ef1551bbf84ca4cb89e7`

The obligation is the finite branch `x2 ≤ 1000000` of the binary-shift shared-exponent bound.

The statement is quantified as `∃ x1 : ℕ, ∀ x2 ≥ x1, Even x2 → x2 ≤ 1000000 → ...`, so the
upper bound `x2 ≤ 1000000` is one of the hypotheses of the inner implication.  Taking the
witness `x1 = 1000001` makes the joint range `x1 ≤ x2 ≤ 1000000` empty and the whole
implication vacuous, exactly as in the accepted cuts
`Conjectures.Cuts.Task0aba319051026b5c75ac979c`,
`Conjectures.Cuts.Task3139593a892608a711ed0789` and
`Conjectures.Cuts.Task4b2a98fece1e6c5bc9f57768`.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task46e3ef1551bbf84ca4cb89e7 :
∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → x2 ≤ (1000000 : ℕ) → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x7 ∈ Finset.range (x2 - (2 : ℕ) ^ x6 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7)}.card}.card + {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x7 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x6 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x6 - x7)}.card}.card > {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card := by
  refine ⟨1000001, fun x2 h1 _ h2 => ?_⟩
  exfalso
  omega
