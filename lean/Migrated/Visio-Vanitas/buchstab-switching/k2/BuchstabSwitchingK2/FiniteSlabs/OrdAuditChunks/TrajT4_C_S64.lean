import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_89 : runCountDp18.go (bins18For 4) (89 - 88) (88 + 1) c_88 = c_89 := by decide +kernel

theorem cstep_90 : runCountDp18.go (bins18For 4) (90 - 89) (89 + 1) c_89 = c_90 := by decide +kernel

theorem cstep_91 : runCountDp18.go (bins18For 4) (91 - 90) (90 + 1) c_90 = c_91 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
