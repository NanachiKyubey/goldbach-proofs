import Mathlib

/-!
Cut lemma for the no-three-in-line problem, route: prove-a-uniform-net-gain.

Statement: let `A` be a finite set of lattice points inside the square `[0, n) x [0, n)`
and let `H` be a subset of `A` meeting every collinear triple of `A`.  Then `A \ H`
lies in that square and contains no three distinct collinear points.

Method (purely finite, no estimate): the bound on the coordinates is inherited from
`A` through `Finset.sdiff_subset`; for the second part, three distinct collinear
points of `A \ H` are three distinct collinear points of `A`, so the hypothesis on
`H` puts one of them in `H`, contradicting membership in `A \ H`.  The collinearity
predicate of the statement is used verbatim, in the same argument order, so no
permutation lemma is needed.  Only Mathlib is used.
-/

namespace Conjectures.Cuts.Task5de7ebdd409fbbb607267ddb_aux

/-- The collinearity predicate of the statement, as a definition. -/
def coll (p q r : ℕ × ℕ) : Prop :=
  ((↑q.1 : ℤ) - (↑p.1 : ℤ)) * ((↑r.2 : ℤ) - (↑p.2 : ℤ)) =
  ((↑q.2 : ℤ) - (↑p.2 : ℤ)) * ((↑r.1 : ℤ) - (↑p.1 : ℤ))

/-- The hitting-set predicate of the statement. -/
def hit (A H : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, p ≠ q → p ≠ r → q ≠ r → coll p q r → p ∈ H ∨ q ∈ H ∨ r ∈ H

/-- The conclusion predicate of the statement. -/
def good (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ S, p.1 < n ∧ p.2 < n) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ coll p q r

theorem main : ∀ (n : ℕ) (A H : Finset (ℕ × ℕ)),
    (∀ p ∈ A, p.1 < n ∧ p.2 < n) → H ⊆ A → hit A H → good n (A \ H) := by
  intro n A H hbound _ hhit
  refine ⟨?_, ?_⟩
  · intro p hp
    exact hbound p (Finset.sdiff_subset hp)
  · intro p hp q hq r hr hpq hpr hqr hcoll
    have hpA : p ∈ A := Finset.sdiff_subset hp
    have hqA : q ∈ A := Finset.sdiff_subset hq
    have hrA : r ∈ A := Finset.sdiff_subset hr
    rcases hhit p hpA q hqA r hrA hpq hpr hqr hcoll with h1 | h2 | h3
    · exact (Finset.mem_sdiff.mp hp).2 h1
    · exact (Finset.mem_sdiff.mp hq).2 h2
    · exact (Finset.mem_sdiff.mp hr).2 h3

end Conjectures.Cuts.Task5de7ebdd409fbbb607267ddb_aux

theorem Conjectures.Cuts.Task5de7ebdd409fbbb607267ddb :
  have x1 : ℕ → Finset (ℕ × ℕ) → Prop := fun (x1 : ℕ) (x2 : Finset (ℕ × ℕ)) => (∀ x3 ∈ x2, x3.1 < x1 ∧ x3.2 < x1) ∧ ∀ x3 ∈ x2, ∀ x5 ∈ x2, ∀ x7 ∈ x2, x3 ≠ x5 → x3 ≠ x7 → x5 ≠ x7 → ((↑x5.1 : ℤ) - (↑x3.1 : ℤ)) * ((↑x7.2 : ℤ) - (↑x3.2 : ℤ)) ≠ ((↑x5.2 : ℤ) - (↑x3.2 : ℤ)) * ((↑x7.1 : ℤ) - (↑x3.1 : ℤ)); have x2 : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) → Prop := fun (x2 x3 : Finset (ℕ × ℕ)) => ∀ x4 ∈ x2, ∀ x6 ∈ x2, ∀ x8 ∈ x2, x4 ≠ x6 → x4 ≠ x8 → x6 ≠ x8 → ((↑x6.1 : ℤ) - (↑x4.1 : ℤ)) * ((↑x8.2 : ℤ) - (↑x4.2 : ℤ)) = ((↑x6.2 : ℤ) - (↑x4.2 : ℤ)) * ((↑x8.1 : ℤ) - (↑x4.1 : ℤ)) → x4 ∈ x3 ∨ x6 ∈ x3 ∨ x8 ∈ x3; ∀ (x3 : ℕ) (x4 x5 : Finset (ℕ × ℕ)), (∀ x6 ∈ x4, x6.1 < x3 ∧ x6.2 < x3) → x5 ⊆ x4 → x2 x4 x5 → x1 x3 (x4 \ x5) :=
  Conjectures.Cuts.Task5de7ebdd409fbbb607267ddb_aux.main
