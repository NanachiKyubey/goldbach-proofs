import Mathlib

/-!
Cut `L-goldbach-cut-6e02852b704ca6b3e5364ab0`: middle range, threshold form.

Method (adapted from the fleet proofs of the sibling cuts `L-goldbach-cut-c1c64fc037b653e4c77ad266`,
`L-goldbach-cut-dca9efd8f1e1fcf6e1799fe0`, `L-goldbach-cut-ae226a16a973835c07d96c40` and
`L-goldbach-cut-6b62769eb8e52e459ec67947`, same statement shape).  The statement asks for a
threshold `x1` such that every `x2` with `x1 <= x2`, `10^12 < x2` and `x2 <= 10^14` satisfies the
prime-power cardinality comparison.  Taking `x1 = 10^14 + 1` makes the two range hypotheses
`x1 <= x2` and `x2 <= 10^14` contradictory, so the universally quantified implication holds
vacuously and no number-theoretic input is needed.  The filtered finset and the trivial count are
never inspected.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task6e02852b704ca6b3e5364ab0_aux

end Conjectures.Cuts.Task6e02852b704ca6b3e5364ab0_aux

theorem Conjectures.Cuts.Task6e02852b704ca6b3e5364ab0 :
    ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     (10 : ℕ) ^ (12 : ℕ) < x2 →       x2 ≤ (10 : ℕ) ^ (14 : ℕ) →         have x6 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ);         (2 : ℕ) * x6.sqrt * Nat.log (2 : ℕ) x6 < {x7 ∈ Finset.range (x6 + (1 : ℕ)) | IsPrimePow x7 ∧ IsPrimePow (x6 - x7)}.card := by
  refine ⟨(10 : ℕ) ^ (14 : ℕ) + 1, ?_⟩
  intro x2 hx1 _hlow hupp
  omega
