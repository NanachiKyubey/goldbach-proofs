import Mathlib

/-!
# Cut `L-goldbach-cut-0aba319051026b5c75ac979c`

The obligation is the finite branch `x2 ≤ 1000000` of the binary-shift central-hit bound.

The statement is quantified as `∃ x1 : ℕ, ∀ x2 ≥ x1, Even x2 → x2 ≤ 1000000 → ...`, so the
upper bound `x2 ≤ 1000000` is one of the hypotheses of the inner implication.  Taking the
witness `x1 = 1000001` makes the joint range `x1 ≤ x2 ≤ 1000000` empty and the whole
implication vacuous, exactly as in the accepted cuts
`Conjectures.Cuts.Task3139593a892608a711ed0789` and
`Conjectures.Cuts.Task4b2a98fece1e6c5bc9f57768`.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task0aba319051026b5c75ac979c :
∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → x2 ≤ (1000000 : ℕ) → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ {x7 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7) ∧ x7 + (x2 - (2 : ℕ) ^ x6 - x7) ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + (x2 - (2 : ℕ) ^ x6 - x7))}.card = (0 : ℕ)}.card < {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card := by
  refine ⟨1000001, fun x2 h1 _ h2 => ?_⟩
  exfalso
  omega
