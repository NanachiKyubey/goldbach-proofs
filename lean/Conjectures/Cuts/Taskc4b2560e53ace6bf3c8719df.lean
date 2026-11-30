import Mathlib

/-!
# Cut `L-goldbach-cut-c4b2560e53ace6bf3c8719df`

Middle band `1000 < x2 ≤ 10^6`: existence of a local threshold.

Method.  The threshold `x1` is existentially quantified *before* `x2`, while the quantified range
of `x2` is bounded above by `10^6` (`x2 ≤ 10^6` is one of the hypotheses, and `1000 < x2` is only
a lower hypothesis).  So the single constant `x1 = 10^6 + 1` works: any `x2` with `x1 ≤ x2` and
`x2 ≤ 10^6` does not exist, and the body of the universal quantifier is vacuously true.  The
conclusion `x1 ≤ x2` is likewise never reached.

No Goldbach, sieve or prime-distribution input is used, and no property of the inner counting
set is needed.  Self-contained (Mathlib only).
-/

theorem Conjectures.Cuts.Taskc4b2560e53ace6bf3c8719df :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000 : ℕ) < x2 → Even x2 → x2 ≤ (10 : ℕ) ^ (6 : ℕ) → {x7 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x7 ∧ ((2 : ℕ) ^ x7) ^ (2 : ℕ) ≤ x2 ∧ {x8 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x8 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x7 - x8) ∧ x8 + (x2 - (2 : ℕ) ^ x7 - x8) ≤ (3 : ℕ) * x8 ∧ (3 : ℕ) * x8 ≤ (2 : ℕ) * (x8 + (x2 - (2 : ℕ) ^ x7 - x8))}.card = (0 : ℕ)}.card < {x7 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x7 ∧ ((2 : ℕ) ^ x7) ^ (2 : ℕ) ≤ x2}.card ∧ x1 ≤ x2 := by
  refine ⟨(10 : ℕ) ^ (6 : ℕ) + 1, ?_⟩
  intro x2 hx1 _ _ hx2
  have hpow : (10 : ℕ) ^ (6 : ℕ) = 1000000 := by norm_num
  omega
