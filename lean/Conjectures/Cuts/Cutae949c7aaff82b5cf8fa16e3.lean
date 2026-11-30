import Mathlib

/-!
# Cut: the two-sided psi error bound splits into two one-sided bounds

The frozen statement bounds `|psi x - x|` by `0.94 * sqrt x` on `[10^15, 10^19]`.
It follows from the upper and the lower one-sided estimate.

* `child 1`: `psi x - x <= 0.94 * sqrt x`
* `child 2`: `-(0.94 * sqrt x) <= psi x - x`
-/

-- child 1 zh: 上侧 psi 误差界，x 在 [10^15, 10^19] 内。
-- child 1 en: Upper one-sided psi error bound for x in [10^15, 10^19].
-- child 2 zh: 下侧 psi 误差界，x 在 [10^15, 10^19] 内。
-- child 2 en: Lower one-sided psi error bound for x in [10^15, 10^19].

theorem Conjectures.Cuts.Cutae949c7aaff82b5cf8fa16e3
    (hUp : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (hLow : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x h1 h2
  exact abs_le.mpr ⟨hLow x h1 h2, hUp x h1 h2⟩
