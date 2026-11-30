import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_P_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_19_P

theorem fstep_40 : runFoldedDp18.go (bins18For 8) true (40 - 36) (36 + 1) f_36.1 f_36.2 = f_40 := by decide +kernel

end TrajF8Q_19_P
end BuchstabSwitchingK2.FiniteSlabs
