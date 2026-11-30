import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_155 : runCountDp18.go (bins18For 2) (155 - 153) (153 + 1) c_153 = c_155 := by decide +kernel

theorem cstep_157 : runCountDp18.go (bins18For 2) (157 - 155) (155 + 1) c_155 = c_157 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
