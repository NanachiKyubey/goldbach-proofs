import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_138 : runCountDp18.go (bins18For 8) (138 - 137) (137 + 1) c_137 = c_138 := by decide +kernel

theorem cstep_139 : runCountDp18.go (bins18For 8) (139 - 138) (138 + 1) c_138 = c_139 := by decide +kernel

theorem cstep_140 : runCountDp18.go (bins18For 8) (140 - 139) (139 + 1) c_139 = c_140 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
