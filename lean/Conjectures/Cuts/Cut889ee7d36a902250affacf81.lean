import Mathlib

/-!
Cut of L-goldbach-cut-dea4b3881ad28d0974de1a33.

The parent is a threshold statement: for every even target beyond some point the
second-moment deviation of the weighted three-power sum is at most the frozen
main term.  The cut splits the threshold into an initial segment and a tail:
the finite range is a self-contained verification problem, while the tail is the
analytic problem.  Taking the larger of the two thresholds gives the parent.

Child 1 zh: 初始段 x4 ≤ 10^6 上的二阶矩界。
Child 1 en: The second-moment bound on the initial segment x4 <= 10^6.
Child 2 zh: 尾段 x4 > 10^6 上的二阶矩界。
Child 2 en: The second-moment bound on the tail x4 > 10^6.
-/

namespace Conjectures.Cuts

theorem Cut889ee7d36a902250affacf81
    (h1 : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ); ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → x4 ≤ 1000000 → Even x4 → ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with Odd x7, (x2 x4 x7 - (2 : ℝ) * ↑(x1 x4) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ ((1 : ℝ) - (1 / 2 : ℝ)) * (2 : ℝ) * ↑x4 * ↑(x1 x4) ^ (6 : ℕ)))
    (h2 : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ); ∃ (x3 : ℕ), ∀ (x4 : ℕ), 1000000 < x4 → x3 ≤ x4 → Even x4 → ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with Odd x7, (x2 x4 x7 - (2 : ℝ) * ↑(x1 x4) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ ((1 : ℝ) - (1 / 2 : ℝ)) * (2 : ℝ) * ↑x4 * ↑(x1 x4) ^ (6 : ℕ)))
    : ((have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ); ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with Odd x7, (x2 x4 x7 - (2 : ℝ) * ↑(x1 x4) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ ((1 : ℝ) - (1 / 2 : ℝ)) * (2 : ℝ) * ↑x4 * ↑(x1 x4) ^ (6 : ℕ))) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2, ?_⟩
  intro x4 hN hEven
  by_cases hle : x4 ≤ 1000000
  · exact hN1 x4 (le_trans (le_max_left _ _) hN) hle hEven
  · exact hN2 x4 (by omega) (le_trans (le_max_right _ _) hN) hEven

end Conjectures.Cuts
