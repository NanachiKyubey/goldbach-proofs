import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_98 : runCountDp18.go (bins18For 8) (98 - 97) (97 + 1) c_97 = c_98 := by decide +kernel

theorem cstep_99 : runCountDp18.go (bins18For 8) (99 - 98) (98 + 1) c_98 = c_99 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
