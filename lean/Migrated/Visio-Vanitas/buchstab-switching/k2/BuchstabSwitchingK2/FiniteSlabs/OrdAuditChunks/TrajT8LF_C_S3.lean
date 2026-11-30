import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem cstep_45 : runCountDp18.go (bins18For 8) (45 - 42) (42 + 1) c_42 = c_45 := by decide +kernel

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
