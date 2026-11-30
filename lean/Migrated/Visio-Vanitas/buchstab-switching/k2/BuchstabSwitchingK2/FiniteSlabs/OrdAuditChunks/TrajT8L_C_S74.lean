import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_132 : runCountDp18.go (bins18For 8) (132 - 131) (131 + 1) c_131 = c_132 := by decide +kernel

theorem cstep_133 : runCountDp18.go (bins18For 8) (133 - 132) (132 + 1) c_132 = c_133 := by decide +kernel

theorem cstep_134 : runCountDp18.go (bins18For 8) (134 - 133) (133 + 1) c_133 = c_134 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
