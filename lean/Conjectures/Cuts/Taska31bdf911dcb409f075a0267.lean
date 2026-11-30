import Mathlib

/-!
# Cut premise 1/2 of `L-joshi-abc-endpoint`

The cut quantifies over coprime pairs `x4`, `x5` that are additionally required to be equal.
Coprimality of a number with itself forces that number to be `1`, so the pair is `(1, 1)` and the
inequality degenerates to `log 2 ≤ (1 + x1) * log (rad 2) + x3`, which holds with `x3 = 0` because
`rad 2 = 2` and `x1 > 0`.  No height machinery is needed for this premise.
-/

theorem Conjectures.Cuts.Taska31bdf911dcb409f075a0267 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4.Coprime x5 → x4 = x5 → Real.log (↑x4 + ↑x5) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) + x3 := by
  intro x1 hx1
  refine ⟨0, ?_⟩
  intro x4 x5 hx4 hx5 hcop heq
  subst heq
  have h1 : x4 = 1 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop
    exact hcop
  subst h1
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  nlinarith
