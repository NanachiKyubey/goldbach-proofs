import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_76 : runCountDp18.go (bins18For 4) (76 - 74) (74 + 1) c_74 = c_76 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
