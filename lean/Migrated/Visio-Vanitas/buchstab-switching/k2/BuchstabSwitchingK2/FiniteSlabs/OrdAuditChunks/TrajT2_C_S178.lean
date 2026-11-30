import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_126 : runCountDp18.go (bins18For 2) (126 - 124) (124 + 1) c_124 = c_126 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
