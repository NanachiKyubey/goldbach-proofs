import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_126 : runCountDp18.go (bins18For 4) (126 - 124) (124 + 1) c_124 = c_126 := by decide +kernel

theorem cstep_128 : runCountDp18.go (bins18For 4) (128 - 126) (126 + 1) c_126 = c_128 := by decide +kernel

theorem cstep_130 : runCountDp18.go (bins18For 4) (130 - 128) (128 + 1) c_128 = c_130 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
