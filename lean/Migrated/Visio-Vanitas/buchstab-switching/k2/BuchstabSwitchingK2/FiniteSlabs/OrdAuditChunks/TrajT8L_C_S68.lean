import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_116 : runCountDp18.go (bins18For 8) (116 - 115) (115 + 1) c_115 = c_116 := by decide +kernel

theorem cstep_117 : runCountDp18.go (bins18For 8) (117 - 116) (116 + 1) c_116 = c_117 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
