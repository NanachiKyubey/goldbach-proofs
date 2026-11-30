import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem cstep_134 : runCountDp18.go (bins18For 1) (134 - 132) (132 + 1) c_132 = c_134 := by decide +kernel

theorem cstep_136 : runCountDp18.go (bins18For 1) (136 - 134) (134 + 1) c_134 = c_136 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
