import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_87 : runCountDp18.go (bins18For 4) (87 - 85) (85 + 1) c_85 = c_87 := by decide +kernel

theorem cstep_88 : runCountDp18.go (bins18For 4) (88 - 87) (87 + 1) c_87 = c_88 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
