import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_106 : runCountDp18.go (bins18For 8) (106 - 105) (105 + 1) c_105 = c_106 := by decide +kernel

theorem cstep_107 : runCountDp18.go (bins18For 8) (107 - 106) (106 + 1) c_106 = c_107 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
