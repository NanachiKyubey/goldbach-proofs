import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_100 : runCountDp18.go (bins18For 4) (100 - 99) (99 + 1) c_99 = c_100 := by decide +kernel

theorem cstep_101 : runCountDp18.go (bins18For 4) (101 - 100) (100 + 1) c_100 = c_101 := by decide +kernel

theorem cstep_102 : runCountDp18.go (bins18For 4) (102 - 101) (101 + 1) c_101 = c_102 := by decide +kernel

theorem cstep_103 : runCountDp18.go (bins18For 4) (103 - 102) (102 + 1) c_102 = c_103 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
