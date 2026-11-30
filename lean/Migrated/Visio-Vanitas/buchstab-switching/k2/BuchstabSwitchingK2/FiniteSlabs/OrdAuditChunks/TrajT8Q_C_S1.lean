import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem cstep_37 : runCountDp18.go (bins18For 8) (37 - 33) (33 + 1) c_33 = c_37 := by decide +kernel

theorem cstep_38 : runCountDp18.go (bins18For 8) (38 - 37) (37 + 1) c_37 = c_38 := by decide +kernel

theorem cstep_39 : runCountDp18.go (bins18For 8) (39 - 38) (38 + 1) c_38 = c_39 := by decide +kernel

theorem cstep_40 : runCountDp18.go (bins18For 8) (40 - 39) (39 + 1) c_39 = c_40 := by decide +kernel

theorem cstep_41 : runCountDp18.go (bins18For 8) (41 - 40) (40 + 1) c_40 = c_41 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
