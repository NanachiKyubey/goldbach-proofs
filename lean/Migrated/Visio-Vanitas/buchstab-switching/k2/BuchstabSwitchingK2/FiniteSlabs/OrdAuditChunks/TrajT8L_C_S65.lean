import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_110 : runCountDp18.go (bins18For 8) (110 - 109) (109 + 1) c_109 = c_110 := by decide +kernel

theorem cstep_111 : runCountDp18.go (bins18For 8) (111 - 110) (110 + 1) c_110 = c_111 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
