import Mathlib

/-!
# 拆题：L-goldbach-cut-a1248a6739ff03b25f2e5ef3

父题：在 `10⁹ ≤ x ≤ 2·10⁹` 上给出 Chebyshev ψ 的显式双侧误差界
`|ψ(x) − x| ≤ 0.94·√x`。

拆法把双侧界拆成两个单侧界：

* `child 1`：上侧 `ψ(x) − x ≤ 0.94·√x`；
* `child 2`：下侧 `−(0.94·√x) ≤ ψ(x) − x`。

父题 ⇐ child 1 ∧ child 2：`abs_le.mpr`。
-/

-- child 1 zh: 上侧误差界 ψ(x) − x ≤ 0.94·√x（在 10⁹ ≤ x ≤ 2·10⁹ 上）。
-- child 1 en: Upper error bound psi(x) - x <= 0.94*sqrt(x) on 1e9 <= x <= 2e9.
-- child 2 zh: 下侧误差界 −(0.94·√x) ≤ ψ(x) − x（同一区间）。
-- child 2 en: Lower error bound -(0.94*sqrt(x)) <= psi(x) - x on the same interval.

theorem Conjectures.Cuts.Cut9754ee732b6ec529732b4588
    (hUpper : ∀ x : ℝ, (10 : ℝ) ^ (9 : ℕ) ≤ x → x ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x)
    (hLower : ∀ x : ℝ, (10 : ℝ) ^ (9 : ℕ) ≤ x → x ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      -(0.94 * √x) ≤ Chebyshev.psi x - x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x h1 h2
  exact abs_le.mpr ⟨hLower x h1 h2, hUpper x h1 h2⟩
