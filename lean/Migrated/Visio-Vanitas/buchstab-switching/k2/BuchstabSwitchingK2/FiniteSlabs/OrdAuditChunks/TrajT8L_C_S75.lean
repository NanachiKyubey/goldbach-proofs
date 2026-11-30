import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_135 : runCountDp18.go (bins18For 8) (135 - 134) (134 + 1) c_134 = c_135 := by decide +kernel

theorem cstep_136 : runCountDp18.go (bins18For 8) (136 - 135) (135 + 1) c_135 = c_136 := by decide +kernel

theorem cstep_137 : runCountDp18.go (bins18For 8) (137 - 136) (136 + 1) c_136 = c_137 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
