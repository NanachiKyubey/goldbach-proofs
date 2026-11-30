import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_123 : runCountDp18.go (bins18For 8) (123 - 122) (122 + 1) c_122 = c_123 := by decide +kernel

theorem cstep_124 : runCountDp18.go (bins18For 8) (124 - 123) (123 + 1) c_123 = c_124 := by decide +kernel

theorem cstep_125 : runCountDp18.go (bins18For 8) (125 - 124) (124 + 1) c_124 = c_125 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
