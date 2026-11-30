import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_114 : runCountDp18.go (bins18For 8) (114 - 113) (113 + 1) c_113 = c_114 := by decide +kernel

theorem cstep_115 : runCountDp18.go (bins18For 8) (115 - 114) (114 + 1) c_114 = c_115 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
