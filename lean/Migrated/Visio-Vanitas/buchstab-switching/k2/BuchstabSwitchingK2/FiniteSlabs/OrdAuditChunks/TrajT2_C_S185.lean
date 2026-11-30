import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_140 : runCountDp18.go (bins18For 2) (140 - 138) (138 + 1) c_138 = c_140 := by decide +kernel

theorem cstep_142 : runCountDp18.go (bins18For 2) (142 - 140) (140 + 1) c_140 = c_142 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
