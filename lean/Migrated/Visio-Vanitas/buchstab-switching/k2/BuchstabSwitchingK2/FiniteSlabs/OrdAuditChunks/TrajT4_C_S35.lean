import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_42 : runCountDp18.go (bins18For 4) (42 - 41) (41 + 1) c_41 = c_42 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
