import BuchstabSwitchingK2.FiniteSlabs.SharedDataExt
import BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-- Pure-kernel certificate for the global Mellin kernel moment table in `sharedGridsExt`. -/
theorem kernelMoments_ok : checkKernelMomentsCert sharedGridsExt = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
