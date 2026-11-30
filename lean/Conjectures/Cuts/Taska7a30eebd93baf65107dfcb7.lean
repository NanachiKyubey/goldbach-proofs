import Mathlib

/-!
# `Conjectures.Cuts.Taska7a30eebd93baf65107dfcb7`

Elementary input of the exceptions route: the correlation sum
`r(m) = ∑_{x2 < m+1} [x2 prime] log x2 * [m - x2 prime] log (m - x2)`
is nonnegative for every `m`.

Both factors of every summand are nonnegative: they are either `0` or `Real.log n`
for a prime `n ≥ 2`, and `Real.log n ≥ 0` when `n ≥ 1`.  Hence each summand is
nonnegative and so is the sum.  No analytic input is needed.
-/

namespace Conjectures.Cuts.Taska7a30eebd93baf65107dfcb7_aux

/-- The logarithmic weight of a prime indicator is nonnegative. -/
lemma prime_log_nonneg (n : ℕ) :
    (0 : ℝ) ≤ if Nat.Prime n then Real.log (↑n : ℝ) else (0 : ℝ) := by
  split_ifs with h
  · have h2 : 2 ≤ n := h.two_le
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact Real.log_nonneg h1
  · exact le_refl 0

/-- Each summand of the correlation sum is nonnegative. -/
lemma term_nonneg (x1 x2 : ℕ) :
    (0 : ℝ) ≤ (if Nat.Prime x2 then Real.log (↑x2 : ℝ) else (0 : ℝ)) *
      if Nat.Prime (x1 - x2) then Real.log (↑(x1 - x2) : ℝ) else (0 : ℝ) :=
  mul_nonneg (prime_log_nonneg x2) (prime_log_nonneg (x1 - x2))

end Conjectures.Cuts.Taska7a30eebd93baf65107dfcb7_aux

theorem Conjectures.Cuts.Taska7a30eebd93baf65107dfcb7 :
    ∀ (x1 : ℕ), (0 : ℝ) ≤ ∑ x2 ∈ Finset.range (x1 + (1 : ℕ)), (if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ)) * if Nat.Prime (x1 - x2) then Real.log ↑(x1 - x2) else (0 : ℝ) := by
  intro x1
  exact Finset.sum_nonneg (fun x2 _ =>
    Conjectures.Cuts.Taska7a30eebd93baf65107dfcb7_aux.term_nonneg x1 x2)
