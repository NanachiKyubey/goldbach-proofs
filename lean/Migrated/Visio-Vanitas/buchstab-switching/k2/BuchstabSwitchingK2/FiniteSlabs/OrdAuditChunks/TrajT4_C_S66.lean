import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_96 : runCountDp18.go (bins18For 4) (96 - 95) (95 + 1) c_95 = c_96 := by decide +kernel

theorem cstep_97 : runCountDp18.go (bins18For 4) (97 - 96) (96 + 1) c_96 = c_97 := by decide +kernel

theorem cstep_98 : runCountDp18.go (bins18For 4) (98 - 97) (97 + 1) c_97 = c_98 := by decide +kernel

theorem cstep_99 : runCountDp18.go (bins18For 4) (99 - 98) (98 + 1) c_98 = c_99 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
