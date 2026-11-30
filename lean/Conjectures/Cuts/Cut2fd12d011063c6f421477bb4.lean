import Mathlib

/-!
# 拆题：L-goldbach-cut-22aed19b8753c4a56f8383c6

父题：`10⁸ < x ≤ 5·10⁸` 上 `ψ(x) − x ≤ 0.94·√x` 且 `x ≥ 0`。

拆法把合取拆成两个独立前提：

* `child 1`：上侧误差界；
* `child 2`：非负性 `0 ≤ x`。

父题 ⇐ child 1 ∧ child 2：直接组装。
-/

-- child 1 zh: 10⁸ < x ≤ 5·10⁸ 时 ψ(x) − x ≤ 0.94·√x。
-- child 1 en: psi(x) - x <= 0.94*sqrt(x) on 1e8 < x <= 5e8.
-- child 2 zh: 同一区间上 0 ≤ x。
-- child 2 en: 0 <= x on the same interval.

theorem Conjectures.Cuts.Cut2fd12d011063c6f421477bb4
    (hUpper : ∀ x : ℝ, (10 : ℝ) ^ (8 : ℕ) < x → x ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x)
    (hNonneg : ∀ x : ℝ, (10 : ℝ) ^ (8 : ℕ) < x → x ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      (0 : ℝ) ≤ x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x h1 h2
  exact ⟨hUpper x h1 h2, hNonneg x h1 h2⟩
