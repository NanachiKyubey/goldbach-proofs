import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_86 : runCountDp18.go (bins18For 2) (86 - 85) (85 + 1) c_85 = c_86 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
