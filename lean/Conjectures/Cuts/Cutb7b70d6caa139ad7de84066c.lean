import Mathlib

/-!
# 拆题：L-goldbach-cut-26791a58b7d33dd6ff7db599

父题：`5·10⁸ ≤ x ≤ 10⁹` 上 `ψ(x) − x ≤ 0.94·√x` 且 `x ≥ 0`。

拆法把合取拆成两个独立前提：

* `child 1`：上侧误差界；
* `child 2`：非负性 `0 ≤ x`。

父题 ⇐ child 1 ∧ child 2：直接组装。
-/

-- child 1 zh: 5·10⁸ ≤ x ≤ 10⁹ 时 ψ(x) − x ≤ 0.94·√x。
-- child 1 en: psi(x) - x <= 0.94*sqrt(x) on 5e8 <= x <= 1e9.
-- child 2 zh: 同一区间上 0 ≤ x。
-- child 2 en: 0 <= x on the same interval.

theorem Conjectures.Cuts.Cutb7b70d6caa139ad7de84066c
    (hUpper : ∀ x : ℝ, (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x)
    (hNonneg : ∀ x : ℝ, (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (9 : ℕ) →
      (0 : ℝ) ≤ x) :
    (∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x h1 h2
  exact ⟨hUpper x h1 h2, hNonneg x h1 h2⟩
