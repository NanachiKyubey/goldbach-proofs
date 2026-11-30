import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D17
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem cstep_141 : runCountDp18.go (bins18For 1) (141 - 139) (139 + 1) c_139 = c_141 := by decide +kernel

theorem cstep_143 : runCountDp18.go (bins18For 1) (143 - 141) (141 + 1) c_141 = c_143 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
