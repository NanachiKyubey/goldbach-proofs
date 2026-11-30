import Mathlib

/-!
# Exchange budget: a uniform net gain yields the claimed density

From `m + r = b + u` and `b = 3 * (p - 1)` we get `(m : ℝ) = 3 * ((p : ℝ) - 1) + (u - r)` in the reals,
and the net-gain hypothesis gives `η * p ≤ u - r`.  Hence `m ≥ 3p - 3 + ηp`, while the target
`(3/2 + η/4) * (2p) = 3p + ηp / 2` differs from that lower bound by `ηp / 2 - 3`, which is
nonnegative exactly when `6 ≤ η * p` — the last hypothesis absorbs the baseline loss of three.
-/

theorem Conjectures.NoThreeInLine.ExchangeBudget :
    ∀ (p b u r m : ℕ) (η : ℝ), 0 < η → 1 ≤ p → b = 3*(p-1) → m+r = b+u →
      η*(p:ℝ) ≤ (u:ℝ)-(r:ℝ) → 6 ≤ η*(p:ℝ) → (3/2+η/4)*(2*(p:ℝ)) ≤ (m:ℝ) := by
  intro p b u r m η _hη hp hb hcard hnet h6
  have hcard' : (m:ℝ) + (r:ℝ) = (b:ℝ) + (u:ℝ) := by exact_mod_cast hcard
  have hb' : (b:ℝ) = 3*((p:ℝ) - 1) := by
    rw [hb, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
    norm_num
  have hgoal : (3/2+η/4)*(2*(p:ℝ)) = 3*(p:ℝ) + η*(p:ℝ)/2 := by ring
  rw [hgoal]
  linarith
