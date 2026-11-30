import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_159 : runCountDp18.go (bins18For 2) (159 - 157) (157 + 1) c_157 = c_159 := by decide +kernel

theorem cstep_161 : runCountDp18.go (bins18For 2) (161 - 159) (159 + 1) c_159 = c_161 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
