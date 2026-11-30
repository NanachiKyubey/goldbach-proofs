import Mathlib

/-!
# 拆题：Conjectures.Cuts.Cutc8b4b72add62e29c7feb07f9

把双侧误差界 `|E| ≤ B` 拆成上侧与下侧两个独立前提。

* `child 1`：上侧 `E ≤ B`；
* `child 2`：下侧 `-B ≤ E`。

父题 ⇐ child 1 ∧ child 2：`abs_le.mpr`。
-/

-- child 1 zh: 上侧误差界 E ≤ B。
-- child 1 en: Upper error bound E <= B.
-- child 2 zh: 下侧误差界 -B ≤ E。
-- child 2 en: Lower error bound -B <= E.

theorem Conjectures.Cuts.Cutc8b4b72add62e29c7feb07f9
    (hUpper : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (hLower : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  exact abs_le.mpr ⟨hLower x1 h1 h2, hUpper x1 h1 h2⟩
