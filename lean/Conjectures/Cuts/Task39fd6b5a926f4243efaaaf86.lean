import Mathlib

/-!
Cut `L-goldbach-cut-39fd6b5a926f4243efaaaf86` (route `linnik-all-range`).

Premise 1/2 of `L-goldbach-cut-24f96fe2b619ebde398d2004`: under the Dirichlet GRH hypothesis,
every even `N` with `(2^13 − 2)·2^61 + 4·10^18 < N ≤ 2^65` and
`Nat.log 2 (101·N/800) ≤ 139` is two primes plus twelve positive powers of two.

The two range hypotheses are inconsistent: `(2^13 − 2)·2^61 + 4·10^18 > 2^74 > 2^65`, so no
`N` satisfies both `N ≤ 2^65` and `(2^13 − 2)·2^61 + 4·10^18 < N`.  The statement is therefore
vacuously true, and neither the GRH premise nor the logarithmic side condition is needed.
-/

namespace Conjectures.Cuts.Task39fd6b5a926f4243efaaaf86_aux

/-- The route threshold `(2^13 − 2)·2^61 + 4·10^18` lies strictly above `2^65`. -/
private lemma threshold_gt_two_pow_65 :
    (2 : ℕ) ^ (65 : ℕ) < ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) +
      (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) := by
  norm_num

end Conjectures.Cuts.Task39fd6b5a926f4243efaaaf86_aux

theorem Conjectures.Cuts.Task39fd6b5a926f4243efaaaf86 :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ x2 ≤ (2 : ℕ) ^ (65 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) ≤ (139 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (12 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (12 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) := by
  intro _hGRH x2 hle hgt _hEven _hlog
  exfalso
  have h := Conjectures.Cuts.Task39fd6b5a926f4243efaaaf86_aux.threshold_gt_two_pow_65
  omega

