import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_148 : runCountDp18.go (bins18For 8) (148 - 147) (147 + 1) c_147 = c_148 := by decide +kernel

theorem cstep_149 : runCountDp18.go (bins18For 8) (149 - 148) (148 + 1) c_148 = c_149 := by decide +kernel

theorem cstep_150 : runCountDp18.go (bins18For 8) (150 - 149) (149 + 1) c_149 = c_150 := by decide +kernel

theorem cstep_151 : runCountDp18.go (bins18For 8) (151 - 150) (150 + 1) c_150 = c_151 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
