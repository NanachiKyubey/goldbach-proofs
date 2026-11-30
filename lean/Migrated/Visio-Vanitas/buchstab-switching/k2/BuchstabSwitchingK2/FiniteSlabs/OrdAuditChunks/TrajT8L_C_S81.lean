import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_156 : runCountDp18.go (bins18For 8) (156 - 155) (155 + 1) c_155 = c_156 := by decide +kernel

theorem cstep_157 : runCountDp18.go (bins18For 8) (157 - 156) (156 + 1) c_156 = c_157 := by decide +kernel

theorem cstep_158 : runCountDp18.go (bins18For 8) (158 - 157) (157 + 1) c_157 = c_158 := by decide +kernel

theorem cstep_159 : runCountDp18.go (bins18For 8) (159 - 158) (158 + 1) c_158 = c_159 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
