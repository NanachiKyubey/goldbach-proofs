import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-1774e326716af39d3417e6d4`: reformulate the bound in square-root form and
isolate the squaring step.

The parent asks, for every positive real exponent `x1`, for a natural threshold `x3` beyond which
every coprime pair `0 < x4 < x5` in the balanced range `x5 ≤ 2 * x4` with `x5 - x4` odd, whose
four-factor radical is below `x5 ^ 2`, satisfies the multiplicative bound
`x5 ^ 2 ≤ rad ^ (1 + x1)`.

Two independent closed premises are isolated.

* `h₁` (square-root form): the same family of pairs satisfies the equivalent two-sided bound
  `x5 ≤ rad ^ ((1 + x1) / 2)`.  This is the analytic content, phrased on the scale of `x5` itself.
* `h₂` (squaring bridge): for a nonnegative real `y` and a natural `r ≥ 1`, the inequality
  `y ≤ r ^ ((1 + x1) / 2)` implies `y ^ 2 ≤ r ^ (1 + x1)`.  This is a purely algebraic step.

The bridge combines them: the first premise gives the square-root bound at the threshold, and the
second premise squares it.
-/

-- child 1 zh: 平方根形式：同一族互素对满足 x5 ≤ rad^((1+x1)/2)。
-- child 1 en: Square-root form: the same family of coprime pairs satisfies x5 ≤ rad^((1+x1)/2).
-- child 2 zh: 平方桥引理：对非负实数 y 与 r ≥ 1，y ≤ r^((1+x1)/2) 蕴含 y^2 ≤ r^(1+x1)。
-- child 2 en: Squaring bridge: for a nonnegative real y and r ≥ 1, y ≤ r^((1+x1)/2) implies y^2 ≤ r^(1+x1).

theorem Conjectures.Cuts.Cuta1f53e9b331bff9227b3433a
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x3 ≤ x5 → x5 ≤ (2 : ℕ) * x4 → x4.Coprime x5 → Odd (x5 - x4) → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → (x5 : ℝ) ≤ (↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) : ℝ) ^ ((1 + x1) / 2))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (y : ℝ) (r : ℕ), 0 ≤ y → (1 : ℕ) ≤ r → y ≤ (r : ℝ) ^ ((1 + x1) / 2) → y ^ 2 ≤ (r : ℝ) ^ (1 + x1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x3 ≤ x5 → x5 ≤ (2 : ℕ) * x4 → x4.Coprime x5 → Odd (x5 - x4) → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → (↑(x5 ^ (2 : ℕ)) : ℝ) ≤ (↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) : ℝ) ^ ((1 : ℝ) + x1)) := by
  intro x1 hx1
  obtain ⟨x3, hcore⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h45 hx3 hx5 hcop hodd hrad => ?_⟩
  have hrad1 : (1 : ℕ) ≤ (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hsqrt := hcore x4 x5 h4 h45 hx3 hx5 hcop hodd hrad
  have hx5 : (0 : ℝ) ≤ (x5 : ℝ) := Nat.cast_nonneg _
  have hsquare := h₂ x1 hx1 (x5 : ℝ) ((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) hx5 hrad1 hsqrt
  exact_mod_cast hsquare
