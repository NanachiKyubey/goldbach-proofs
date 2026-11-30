import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_119 : runCountDp18.go (bins18For 2) (119 - 117) (117 + 1) c_117 = c_119 := by decide +kernel

theorem cstep_120 : runCountDp18.go (bins18For 2) (120 - 119) (119 + 1) c_119 = c_120 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
