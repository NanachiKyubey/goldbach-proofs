import Mathlib

/-!
# Goldbach numbers in an interval (definition only)

A definition-only module, so that statements about the number of Goldbach numbers in a window can be printed and
re-elaborated without a `Decidable` instance in scope.
-/

namespace Goldbach

open Finset
open scoped Classical in
/-- The even `n` with `a < n ≤ b` that are sums of two primes. -/
noncomputable def goldbachNumbersIn (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter fun n => Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

end Goldbach
