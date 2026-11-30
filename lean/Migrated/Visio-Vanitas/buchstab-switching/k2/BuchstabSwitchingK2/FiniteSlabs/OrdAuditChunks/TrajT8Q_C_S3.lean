import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem cstep_47 : runCountDp18.go (bins18For 8) (47 - 46) (46 + 1) c_46 = c_47 := by decide +kernel

theorem cstep_48 : runCountDp18.go (bins18For 8) (48 - 47) (47 + 1) c_47 = c_48 := by decide +kernel

theorem cstep_49 : runCountDp18.go (bins18For 8) (49 - 48) (48 + 1) c_48 = c_49 := by decide +kernel

theorem cstep_50 : runCountDp18.go (bins18For 8) (50 - 49) (49 + 1) c_49 = c_50 := by decide +kernel

theorem cstep_51 : runCountDp18.go (bins18For 8) (51 - 50) (50 + 1) c_50 = c_51 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
