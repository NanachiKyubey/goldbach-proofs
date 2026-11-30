import Mathlib

/-!
# Premise 1/2 of the cut `L-quadratic-primes-cut-0764ef2cc282b9761015a627`

Elementary cube-root sandwich: for every `x1` the witness `x2 = x1 + 1` together with
`x3 = Nat.nthRoot 3 (4 * x2 ^ 2) + 1` satisfies `(x3 - 1) ^ 3 < 4 * x2 ^ 2 + 1 ≤ x3 ^ 3`.
The two bounds are `Nat.pow_nthRoot_le` and `Nat.lt_pow_nthRoot_add_one`; the step
`x3 - 1 = Nat.nthRoot 3 (4 * x2 ^ 2)` is `omega`.  Adapted from the `cube_bounds` lemma of
the accepted cut module `Conjectures.Cuts.Task22d76832486e72da8ca0103d`.
-/

namespace Conjectures.Cuts.Task56f5c70acb1f06d2feb3e97b_aux

def val (k : ℕ) : ℕ := 4 * k ^ 2 + 1

def X6 (n : ℕ) : ℕ := Nat.nthRoot 3 (4 * n ^ 2) + 1

lemma cube_bounds (n : ℕ) : (X6 n - 1) ^ 3 < val n ∧ val n ≤ (X6 n) ^ 3 := by
  have h1 : Nat.nthRoot 3 (4 * n ^ 2) ^ 3 ≤ 4 * n ^ 2 :=
    Nat.pow_nthRoot_le (Or.inl (by decide))
  have h2 : 4 * n ^ 2 < (Nat.nthRoot 3 (4 * n ^ 2) + 1) ^ 3 :=
    Nat.lt_pow_nthRoot_add_one (by decide) (4 * n ^ 2)
  have h3 : X6 n - 1 = Nat.nthRoot 3 (4 * n ^ 2) := by unfold X6; omega
  have h4 : X6 n = Nat.nthRoot 3 (4 * n ^ 2) + 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [h3]; unfold val; omega
  · rw [h4]; unfold val; omega

end Conjectures.Cuts.Task56f5c70acb1f06d2feb3e97b_aux

theorem Conjectures.Cuts.Task56f5c70acb1f06d2feb3e97b :
∀ (x1 : ℕ), ∃ (x2 : ℕ) (x3 : ℕ), x1 < x2 ∧ (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) ≤ x3 ^ (3 : ℕ) ∧ (x3 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) := by
  intro x1
  refine ⟨x1 + 1, Conjectures.Cuts.Task56f5c70acb1f06d2feb3e97b_aux.X6 (x1 + 1), by omega, ?_, ?_⟩
  · have h := (Conjectures.Cuts.Task56f5c70acb1f06d2feb3e97b_aux.cube_bounds (x1 + 1)).2
    simpa only [Conjectures.Cuts.Task56f5c70acb1f06d2feb3e97b_aux.val] using h
  · have h := (Conjectures.Cuts.Task56f5c70acb1f06d2feb3e97b_aux.cube_bounds (x1 + 1)).1
    simpa only [Conjectures.Cuts.Task56f5c70acb1f06d2feb3e97b_aux.val] using h
