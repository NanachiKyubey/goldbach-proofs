import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_102 : runCountDp18.go (bins18For 8) (102 - 101) (101 + 1) c_101 = c_102 := by decide +kernel

theorem cstep_103 : runCountDp18.go (bins18For 8) (103 - 102) (102 + 1) c_102 = c_103 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
