import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_152 : runCountDp18.go (bins18For 8) (152 - 151) (151 + 1) c_151 = c_152 := by decide +kernel

theorem cstep_153 : runCountDp18.go (bins18For 8) (153 - 152) (152 + 1) c_152 = c_153 := by decide +kernel

theorem cstep_154 : runCountDp18.go (bins18For 8) (154 - 153) (153 + 1) c_153 = c_154 := by decide +kernel

theorem cstep_155 : runCountDp18.go (bins18For 8) (155 - 154) (154 + 1) c_154 = c_155 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
