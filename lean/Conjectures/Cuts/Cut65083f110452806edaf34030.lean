import Mathlib

/-!
# 拆题：L-goldbach-cut-09cef3d71e75e20fbbb206ce

父题：在 `log x ≥ 3000`（即 x ≥ e³⁰⁰⁰）上给出 Chebyshev ψ 的单侧下界
`−(875e-9·x/log x) ≤ ψ(x) − x`。

拆法把单侧下界化到双侧界，并把常数正性独立出来：

* `child 1`：同一区间上的双侧界 `|ψ(x) − x| ≤ 875e-9·x/log x`（比父题强）；
* `child 2`：常数核对 `0 < 875e-9`。

父题 ⇐ child 1 ∧ child 2：由 `abs_le` 取下侧分量。
-/

-- child 1 zh: 在 log x ≥ 3000 上，ψ(x) − x 的双侧误差不超过 875e-9·x/log x。
-- child 1 en: Two-sided error bound |psi(x) - x| <= 875e-9 * x / log x for log x >= 3000.
-- child 2 zh: 常数核对 0 < 875e-9。
-- child 2 en: The constant check 0 < 875e-9.

theorem Conjectures.Cuts.Cut65083f110452806edaf34030
    (hMain : ∀ x : ℝ, (2 : ℝ) < x → (3000 : ℝ) ≤ Real.log x →
      |Chebyshev.psi x - x| ≤ 875e-9 * x / Real.log x)
    (hConst : (0 : ℝ) < 875e-9) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 →
      -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x h1 h2
  exact (abs_le.mp (hMain x h1 h2)).1
