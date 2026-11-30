import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_144 : runCountDp18.go (bins18For 8) (144 - 143) (143 + 1) c_143 = c_144 := by decide +kernel

theorem cstep_145 : runCountDp18.go (bins18For 8) (145 - 144) (144 + 1) c_144 = c_145 := by decide +kernel

theorem cstep_146 : runCountDp18.go (bins18For 8) (146 - 145) (145 + 1) c_145 = c_146 := by decide +kernel

theorem cstep_147 : runCountDp18.go (bins18For 8) (147 - 146) (146 + 1) c_146 = c_147 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
