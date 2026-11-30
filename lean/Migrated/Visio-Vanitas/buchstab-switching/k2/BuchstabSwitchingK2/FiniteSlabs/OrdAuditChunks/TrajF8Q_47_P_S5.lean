import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_47_P

theorem fstep_47 : runFoldedDp18.go (bins18For 8) true (47 - 46) (46 + 1) f_46.1 f_46.2 = f_47 := by decide +kernel

theorem fstep_48 : runFoldedDp18.go (bins18For 8) true (48 - 47) (47 + 1) f_47.1 f_47.2 = f_48 := by decide +kernel

end TrajF8Q_47_P
end BuchstabSwitchingK2.FiniteSlabs
