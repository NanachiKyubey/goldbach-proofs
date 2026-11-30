import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_120 : runCountDp18.go (bins18For 8) (120 - 119) (119 + 1) c_119 = c_120 := by decide +kernel

theorem cstep_121 : runCountDp18.go (bins18For 8) (121 - 120) (120 + 1) c_120 = c_121 := by decide +kernel

theorem cstep_122 : runCountDp18.go (bins18For 8) (122 - 121) (121 + 1) c_121 = c_122 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
