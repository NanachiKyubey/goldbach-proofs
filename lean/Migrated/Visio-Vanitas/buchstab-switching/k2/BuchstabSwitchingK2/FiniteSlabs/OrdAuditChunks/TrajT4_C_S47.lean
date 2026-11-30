import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_54 : runCountDp18.go (bins18For 4) (54 - 53) (53 + 1) c_53 = c_54 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
