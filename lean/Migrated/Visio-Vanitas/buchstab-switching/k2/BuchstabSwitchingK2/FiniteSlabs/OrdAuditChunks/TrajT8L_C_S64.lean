import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_108 : runCountDp18.go (bins18For 8) (108 - 107) (107 + 1) c_107 = c_108 := by decide +kernel

theorem cstep_109 : runCountDp18.go (bins18For 8) (109 - 108) (108 + 1) c_108 = c_109 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
