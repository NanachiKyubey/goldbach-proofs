import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
# An explicit bound for the Chebyshev function θ under the Riemann hypothesis

The verified theorem `Conjectures.Goldbach.RhSchoenfeldPsi` gives
`|ψ(x) − x| ≤ √x (log x)^2 / (8π)` for `x ≥ 73.2` under RH, and
`Conjectures.Goldbach.ExplicitPsiSubTheta` bounds the prime-power correction
`0 ≤ ψ(x) − θ(x) ≤ (log 4) √x + 2 x^(1/3) log x`.  Together they give an explicit
RH bound for `θ`.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace RhTheta

/-- Under the Riemann hypothesis, for every `x ≥ 73.2`,
`|θ(x) − x| ≤ √x (log x)^2 / (8π) + (log 4) √x + 2 x^(1/3) log x`. -/
theorem rh_theta_bound (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (x : ℝ) (hx : (73.2 : ℝ) ≤ x) :
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hψ := RhSchoenfeldPsi hRH x hx
  have hθ := ExplicitPsiSubTheta x (by linarith)
  have hdiff : |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)| ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    rw [abs_of_nonpos]
    · linarith [hθ.2]
    · linarith [hθ.1]
  have htri := abs_sub_le
    ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)))
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)) x
  linarith

end RhTheta
end Conjectures.Goldbach
