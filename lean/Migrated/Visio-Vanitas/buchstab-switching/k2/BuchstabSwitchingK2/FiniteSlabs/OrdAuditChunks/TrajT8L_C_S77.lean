import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_141 : runCountDp18.go (bins18For 8) (141 - 140) (140 + 1) c_140 = c_141 := by decide +kernel

theorem cstep_142 : runCountDp18.go (bins18For 8) (142 - 141) (141 + 1) c_141 = c_142 := by decide +kernel

theorem cstep_143 : runCountDp18.go (bins18For 8) (143 - 142) (142 + 1) c_142 = c_143 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
