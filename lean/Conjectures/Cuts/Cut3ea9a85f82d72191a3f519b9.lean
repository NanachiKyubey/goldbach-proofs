import Mathlib

/-!
Cut of L-goldbach-cut-4bb11765c6173062c9729b8e.

The parent is a threshold statement on a von Mangoldt correlation sum.  The cut
splits the threshold into an initial segment and a tail: the finite range is a
self-contained verification problem, the tail is the analytic problem, and the
larger of the two thresholds gives the parent.

Child 1 zh: 初始段 x6 ≤ 10^6 上的相关和界。
Child 1 en: The correlation-sum bound on the initial segment x6 <= 10^6.
Child 2 zh: 尾段 x6 > 10^6 上的相关和界。
Child 2 en: The correlation-sum bound on the tail x6 > 10^6.
-/

namespace Conjectures.Cuts

theorem Cut3ea9a85f82d72191a3f519b9
    (h1 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1; have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x6 ≤ 1000000 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x2 x1 x13 (x7 ^ (2 : ℕ)) - x2 x1 x13 x7 / ↑x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ)))
    (h2 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1; have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), 1000000 < x6 → x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x2 x1 x13 (x7 ^ (2 : ℕ)) - x2 x1 x13 x7 / ↑x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ)))
    : ((have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1; have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x2 x1 x13 (x7 ^ (2 : ℕ)) - x2 x1 x13 x7 / ↑x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ))) := by
  dsimp only at h1 h2 ⊢
  intro x3 hx3
  obtain ⟨N1, hN1⟩ := h1 x3 hx3
  obtain ⟨N2, hN2⟩ := h2 x3 hx3
  refine ⟨max N1 N2, ?_⟩
  intro x6 x7 hN h2le hp hle1 hle2
  by_cases hb : x6 ≤ 1000000
  · exact hN1 x6 x7 (le_trans (le_max_left _ _) hN) hb h2le hp hle1 hle2
  · exact hN2 x6 x7 (by omega) (le_trans (le_max_right _ _) hN) h2le hp hle1 hle2

end Conjectures.Cuts
