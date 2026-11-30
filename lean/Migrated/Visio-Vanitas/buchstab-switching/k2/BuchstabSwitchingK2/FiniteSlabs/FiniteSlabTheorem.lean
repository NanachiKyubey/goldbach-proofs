import BuchstabSwitchingK2.AllEvenAssembly
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwitchedAllChunks

/-!
# Pure-GRH Finite-Slab Closure (`[4 * 10^18, 10^25000]`)

Discharges the 18-chunk switched-sum hypothesis `SwitchedAll18BoundHyp` via
`SwAuditChunks.switched_all18_bound_of_grh` to close `[4 * 10^18, 10^1600]` and
`[4 * 10^18, 10^25000]` under pure Dirichlet GRH alone.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped ArithmeticFunction.Omega

namespace BuchstabSwitchingK2.FiniteSlabs

/-- Pure-GRH `1 + 2` theorem on the fine finite range `[4 * 10^18, 10^1600]`. -/
theorem chen_4e18_to_1e1600_pure_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 1600 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  finite_slab_4e18_to_1e1600_of_switched hGRH
    (bins18Valid_of_grh hGRH)
    foldedHeadProf18_valid
    sharedTreeMetaTab_valid
    (SwAuditChunks.switched_all18_bound_of_grh hGRH)

/-- Pure-GRH `1 + 2` theorem across the full finite range `[4 * 10^18, 10^25000]`. -/
theorem chen_4e18_to_1e25000_pure_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 25000 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  BuchstabSwitchingK2.chen_4e18_to_1e25000_of_switched hGRH
    (SwAuditChunks.switched_all18_bound_of_grh hGRH)

end BuchstabSwitchingK2.FiniteSlabs
