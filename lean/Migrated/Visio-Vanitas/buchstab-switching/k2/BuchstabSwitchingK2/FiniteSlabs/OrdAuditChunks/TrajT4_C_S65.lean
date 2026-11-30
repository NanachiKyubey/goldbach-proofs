import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_92 : runCountDp18.go (bins18For 4) (92 - 91) (91 + 1) c_91 = c_92 := by decide +kernel

theorem cstep_93 : runCountDp18.go (bins18For 4) (93 - 92) (92 + 1) c_92 = c_93 := by decide +kernel

theorem cstep_94 : runCountDp18.go (bins18For 4) (94 - 93) (93 + 1) c_93 = c_94 := by decide +kernel

theorem cstep_95 : runCountDp18.go (bins18For 4) (95 - 94) (94 + 1) c_94 = c_95 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
