import BuchstabSwitchingK2.AllEvenAssembly
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwitchedAllChunks

/-!
# Complete Pure-GRH All-Even `1 + 2` Theorem (`BuchstabSwitchingK2.AllEvenOnePlusTwo`)

Closes every even integer `N ≥ 4 * 10^18` under pure Dirichlet GRH
(`External.DirichletLNonvanishingRightOfHalf`) alone, and every even integer `N ≥ 4`
(`AllEvenPrimePlusAlmostPrime 2`) when paired with `External.SmallEvenPremise`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped ArithmeticFunction.Omega

namespace BuchstabSwitchingK2

/-- **Pure-GRH All-Even `1 + 2` Theorem (`N ≥ 4 * 10^18`)**:
Zero external premises beyond `External.DirichletLNonvanishingRightOfHalf`. -/
theorem chen_above_4e18_pure_grh
    (hGRH : External.DirichletLNonvanishingRightOfHalf) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  chen_above_4e18_of_switched hGRH
    (FiniteSlabs.SwAuditChunks.switched_all18_bound_of_grh hGRH)

/-- **Complete All-Even `1 + 2` Theorem (`N ≥ 4`)**:
Every even `N ≥ 4` is `p + m` with `p` prime, `0 < m`, and `Ω m ≤ 2`, assuming only
`External.DirichletLNonvanishingRightOfHalf` and `External.SmallEvenPremise`. -/
theorem all_even_one_plus_two_pure_grh
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hSmall : External.SmallEvenPremise) :
    AllEvenPrimePlusAlmostPrime 2 :=
  all_even_one_plus_two_of_switched hGRH hSmall
    (FiniteSlabs.SwAuditChunks.switched_all18_bound_of_grh hGRH)

/-- Bundled `ExternalCitedPremises` corollary (`{grh, small_even}`). -/
theorem all_even_one_plus_two_of_cited_premises
    (hCited : CitedPremises.ExternalCitedPremises) :
    AllEvenPrimePlusAlmostPrime 2 :=
  all_even_one_plus_two_pure_grh hCited.grh hCited.small_even

/-- Sharpened small-even tail variant (`[4, 200)` verified in the Lean kernel by
`CitedPremises.smallEven_below_200`, leaving only `[200, 4 * 10^18)`). -/
theorem all_even_one_plus_two_of_small_tail
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hTail : CitedPremises.SmallEvenRangePremise 200 External.finiteCutoff) :
    AllEvenPrimePlusAlmostPrime 2 :=
  all_even_one_plus_two_pure_grh hGRH (CitedPremises.finiteSmallEven_of_tail hTail)

end BuchstabSwitchingK2
