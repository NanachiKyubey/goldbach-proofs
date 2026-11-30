import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_119 : runCountDp18.go (bins18For 4) (119 - 118) (118 + 1) c_118 = c_119 := by decide +kernel

theorem cstep_120 : runCountDp18.go (bins18For 4) (120 - 119) (119 + 1) c_119 = c_120 := by decide +kernel

theorem cstep_122 : runCountDp18.go (bins18For 4) (122 - 120) (120 + 1) c_120 = c_122 := by decide +kernel

theorem cstep_124 : runCountDp18.go (bins18For 4) (124 - 122) (122 + 1) c_122 = c_124 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
