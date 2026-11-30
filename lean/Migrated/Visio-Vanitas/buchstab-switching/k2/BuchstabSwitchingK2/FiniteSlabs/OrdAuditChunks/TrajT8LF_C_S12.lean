import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem cstep_79 : runCountDp18.go (bins18For 8) (79 - 75) (75 + 1) c_75 = c_79 := by decide +kernel

theorem cstep_80 : runCountDp18.go (bins18For 8) (80 - 79) (79 + 1) c_79 = c_80 := by decide +kernel

theorem cstep_81 : runCountDp18.go (bins18For 8) (81 - 80) (80 + 1) c_80 = c_81 := by decide +kernel

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
