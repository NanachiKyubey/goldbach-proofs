import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem cstep_82 : runCountDp18.go (bins18For 8) (82 - 81) (81 + 1) c_81 = c_82 := by decide +kernel

theorem cstep_83 : runCountDp18.go (bins18For 8) (83 - 82) (82 + 1) c_82 = c_83 := by decide +kernel

theorem cstep_84 : runCountDp18.go (bins18For 8) (84 - 83) (83 + 1) c_83 = c_84 := by decide +kernel

theorem cstep_85 : runCountDp18.go (bins18For 8) (85 - 84) (84 + 1) c_84 = c_85 := by decide +kernel

theorem cstep_86 : runCountDp18.go (bins18For 8) (86 - 85) (85 + 1) c_85 = c_86 := by decide +kernel

theorem cstep_87 : runCountDp18.go (bins18For 8) (87 - 86) (86 + 1) c_86 = c_87 := by decide +kernel

theorem cstep_88 : runCountDp18.go (bins18For 8) (88 - 87) (87 + 1) c_87 = c_88 := by decide +kernel

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
