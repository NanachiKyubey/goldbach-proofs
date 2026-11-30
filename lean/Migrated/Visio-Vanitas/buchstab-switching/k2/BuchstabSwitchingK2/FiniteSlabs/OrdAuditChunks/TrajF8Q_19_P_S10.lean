import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_P_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_19_P

theorem fstep_58 : runFoldedDp18.go (bins18For 8) true (58 - 55) (55 + 1) f_55.1 f_55.2 = f_58 := by decide +kernel

end TrajF8Q_19_P
end BuchstabSwitchingK2.FiniteSlabs
