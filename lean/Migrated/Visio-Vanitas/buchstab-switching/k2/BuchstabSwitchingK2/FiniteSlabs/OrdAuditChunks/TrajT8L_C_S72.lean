import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_126 : runCountDp18.go (bins18For 8) (126 - 125) (125 + 1) c_125 = c_126 := by decide +kernel

theorem cstep_127 : runCountDp18.go (bins18For 8) (127 - 126) (126 + 1) c_126 = c_127 := by decide +kernel

theorem cstep_128 : runCountDp18.go (bins18For 8) (128 - 127) (127 + 1) c_127 = c_128 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
