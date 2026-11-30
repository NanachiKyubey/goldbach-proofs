import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_144 : runCountDp18.go (bins18For 2) (144 - 142) (142 + 1) c_142 = c_144 := by decide +kernel

theorem cstep_145 : runCountDp18.go (bins18For 2) (145 - 144) (144 + 1) c_144 = c_145 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
