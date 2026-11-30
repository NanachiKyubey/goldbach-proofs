import BuchstabSwitchingK2.TailPureGRH.TailPureGRH
import BuchstabSwitchingK2.TailPureGRH.SmoothedBSetDispersion

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ArithmeticFunction.Omega

namespace BuchstabSwitchingK2.TailPureGRH

/-- Pure-GRH asymptotic 1 + 2 theorem for all even `N ≥ 10 ^ 25000`,
depending only on `UpstreamGRHPremise` (zero external premises, zero `sorry`). -/
theorem chen_above_1e25000_pure_grh
    (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) :
    ∀ N : ℕ, 10 ^ 25000 ≤ N → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  chen_above_1e25000_pure_grh_of_B_side hGRH (smoothedBSet_selberg_upper_tail_1e25000 hGRH)

#print axioms chen_above_1e25000_pure_grh

end BuchstabSwitchingK2.TailPureGRH
