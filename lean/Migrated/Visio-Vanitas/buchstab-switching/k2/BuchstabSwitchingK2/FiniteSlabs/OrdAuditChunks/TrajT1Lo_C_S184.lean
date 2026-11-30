import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem cstep_86 : runCountDp18.go (bins18For 1) (86 - 85) (85 + 1) c_85 = c_86 := by decide +kernel

theorem cstep_87 : runCountDp18.go (bins18For 1) (87 - 86) (86 + 1) c_86 = c_87 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
