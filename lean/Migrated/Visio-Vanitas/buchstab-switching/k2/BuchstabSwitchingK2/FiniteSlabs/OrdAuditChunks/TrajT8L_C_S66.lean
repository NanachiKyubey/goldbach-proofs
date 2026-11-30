import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_112 : runCountDp18.go (bins18For 8) (112 - 111) (111 + 1) c_111 = c_112 := by decide +kernel

theorem cstep_113 : runCountDp18.go (bins18For 8) (113 - 112) (112 + 1) c_112 = c_113 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
