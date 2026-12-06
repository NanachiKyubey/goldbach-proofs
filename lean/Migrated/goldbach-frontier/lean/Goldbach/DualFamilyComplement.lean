import Goldbach.DualFamily

/-!
# The dual-family bound, stated with a set difference

`Goldbach.DualFamily.dual_family_exceptional` counts the units that are not prime ratios with a
`Finset.filter`. Here the same bound is stated for the set difference `Finset.univ \ ratioSet N`,
which is the form used in `Goldbach.Challenge`.

This restatement is kept in a module that does not import the proof of the Riemann hypothesis for
Dirichlet `L`-functions: that library declares a classical decidability instance globally, so a
statement about `(ZMod N)ˣ` elaborated after importing it carries a different (propositionally
equal, not definitionally equal) `Fintype` instance than the same statement in `Goldbach.Challenge`.
-/

namespace Goldbach.DualFamily

open Finset

/-- All but `C (log N)^5` units mod `N` are ratios of two primes, with the exceptional set written
as `Finset.univ \ ratioSet N`. -/
theorem dual_family_exceptional_sdiff (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      (((Finset.univ : Finset (ZMod N)ˣ) \ ratioSet N).card : ℝ) ≤ C * Real.log N ^ 5 := by
  simpa only [Finset.filter_notMem_eq_sdiff] using dual_family_exceptional H

end Goldbach.DualFamily
