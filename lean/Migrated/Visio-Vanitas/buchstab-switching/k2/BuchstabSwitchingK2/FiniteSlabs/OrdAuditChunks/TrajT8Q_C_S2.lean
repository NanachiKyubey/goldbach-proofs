import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem cstep_42 : runCountDp18.go (bins18For 8) (42 - 41) (41 + 1) c_41 = c_42 := by decide +kernel

theorem cstep_43 : runCountDp18.go (bins18For 8) (43 - 42) (42 + 1) c_42 = c_43 := by decide +kernel

theorem cstep_44 : runCountDp18.go (bins18For 8) (44 - 43) (43 + 1) c_43 = c_44 := by decide +kernel

theorem cstep_45 : runCountDp18.go (bins18For 8) (45 - 44) (44 + 1) c_44 = c_45 := by decide +kernel

theorem cstep_46 : runCountDp18.go (bins18For 8) (46 - 45) (45 + 1) c_45 = c_46 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
