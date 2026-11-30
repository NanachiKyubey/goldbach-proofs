import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem cstep_52 : runCountDp18.go (bins18For 8) (52 - 51) (51 + 1) c_51 = c_52 := by decide +kernel

theorem cstep_53 : runCountDp18.go (bins18For 8) (53 - 52) (52 + 1) c_52 = c_53 := by decide +kernel

theorem cstep_54 : runCountDp18.go (bins18For 8) (54 - 53) (53 + 1) c_53 = c_54 := by decide +kernel

theorem cstep_55 : runCountDp18.go (bins18For 8) (55 - 54) (54 + 1) c_54 = c_55 := by decide +kernel

theorem cstep_56 : runCountDp18.go (bins18For 8) (56 - 55) (55 + 1) c_55 = c_56 := by decide +kernel

theorem cstep_57 : runCountDp18.go (bins18For 8) (57 - 56) (56 + 1) c_56 = c_57 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
