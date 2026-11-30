import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem cstep_109 : runCountDp18.go (bins18For 1) (109 - 108) (108 + 1) c_108 = c_109 := by decide +kernel

theorem cstep_111 : runCountDp18.go (bins18For 1) (111 - 109) (109 + 1) c_109 = c_111 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
