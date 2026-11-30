import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D15
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_147 : runCountDp18.go (bins18For 2) (147 - 145) (145 + 1) c_145 = c_147 := by decide +kernel

theorem cstep_149 : runCountDp18.go (bins18For 2) (149 - 147) (147 + 1) c_147 = c_149 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
