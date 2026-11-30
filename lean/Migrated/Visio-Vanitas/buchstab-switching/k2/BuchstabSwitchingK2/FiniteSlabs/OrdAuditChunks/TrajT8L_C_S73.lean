import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_129 : runCountDp18.go (bins18For 8) (129 - 128) (128 + 1) c_128 = c_129 := by decide +kernel

theorem cstep_130 : runCountDp18.go (bins18For 8) (130 - 129) (129 + 1) c_129 = c_130 := by decide +kernel

theorem cstep_131 : runCountDp18.go (bins18For 8) (131 - 130) (130 + 1) c_130 = c_131 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
