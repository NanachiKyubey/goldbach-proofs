import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task54c09ddccbc2c387dd260b19`

Small-range truncation of the minor-truncation route: there is a threshold beyond which
every even `x2 ≤ 1000` has a positive number of witnesses in the indicated finset, i.e.
representations `x2 = p + q + ∑_{i < 5} 2 ^ (k_i + 1)` with `p`, `q` prime.

The quantified statement is `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ 1000 → Even x2 → …`, so the
largest admissible threshold is `x1 = 1000`; then `x1 ≤ x2 ≤ 1000` pins `x2` to the single
value `1000`, and the hypothesis `Even x2` is not needed.  The finset is shown nonempty by
exhibiting the element `x6 = (3, ![8, 7, 6, 5, 4])`, which encodes

`1000 = 3 + 5 + (2 ^ 9 + 2 ^ 8 + 2 ^ 7 + 2 ^ 6 + 2 ^ 5)`,

with `3` and `1000 - (3 + 992) = 5` both prime; the second component lies in
`Finset.range 1001` coordinatewise.
Self-contained: Mathlib only.  Adapted from the sibling cut proofs
`Conjectures.Cuts.Task45be0baec954fe3d5dcf2313` and
`Conjectures.Cuts.Task4ae14f5f92e664fc722daef9`.
-/

theorem Conjectures.Cuts.Task54c09ddccbc2c387dd260b19 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → Even x2 → (0 : ℕ) < {x6 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x6 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x6.1 ∧ Nat.Prime (x2 - (x6.1 + ∑ x7 : Fin (5 : ℕ), (2 : ℕ) ^ (x6.2 x7 + (1 : ℕ))))}.card ∧ (0 : ℕ) ≤ x2 := by
  refine ⟨1000, ?_⟩
  intro x2 hx1 hx2 _
  have hx : x2 = 1000 := by omega
  subst hx
  refine ⟨?_, Nat.zero_le _⟩
  refine Finset.card_pos.mpr ⟨(3, ![8, 7, 6, 5, 4]), ?_⟩
  rw [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [Finset.product_eq_sprod, Finset.mem_product]
    refine ⟨Finset.mem_range.mpr (by norm_num), ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i <;> norm_num [Finset.mem_range]
  · refine ⟨by norm_num, ?_⟩
    rw [Fin.sum_univ_five]
    norm_num
