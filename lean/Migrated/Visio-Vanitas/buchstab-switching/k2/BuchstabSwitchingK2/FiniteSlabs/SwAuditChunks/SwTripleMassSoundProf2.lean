import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundQuadCentre
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundLinearCase

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- The evaluated profiles bound the sharp mass of every certified group in either mode. -/
theorem evalCellProfs_groupCentreFromProfs_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert} : GroupCentreEstimate k N c := by
  cases hm : c.mode with
  | quad => exact centreEstimate_quad hGRH hm
  | linear => exact centreEstimate_linear hGRH hm

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
