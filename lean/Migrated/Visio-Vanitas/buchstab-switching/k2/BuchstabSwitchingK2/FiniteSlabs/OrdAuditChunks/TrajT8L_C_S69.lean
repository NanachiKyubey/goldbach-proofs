import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_118 : runCountDp18.go (bins18For 8) (118 - 117) (117 + 1) c_117 = c_118 := by decide +kernel

theorem cstep_119 : runCountDp18.go (bins18For 8) (119 - 118) (118 + 1) c_118 = c_119 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
