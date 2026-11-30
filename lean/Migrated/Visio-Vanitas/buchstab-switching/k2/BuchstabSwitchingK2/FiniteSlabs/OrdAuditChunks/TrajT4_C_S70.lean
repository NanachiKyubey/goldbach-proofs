import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_114 : runCountDp18.go (bins18For 4) (114 - 113) (113 + 1) c_113 = c_114 := by decide +kernel

theorem cstep_115 : runCountDp18.go (bins18For 4) (115 - 114) (114 + 1) c_114 = c_115 := by decide +kernel

theorem cstep_116 : runCountDp18.go (bins18For 4) (116 - 115) (115 + 1) c_115 = c_116 := by decide +kernel

theorem cstep_117 : runCountDp18.go (bins18For 4) (117 - 116) (116 + 1) c_116 = c_117 := by decide +kernel

theorem cstep_118 : runCountDp18.go (bins18For 4) (118 - 117) (117 + 1) c_117 = c_118 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
