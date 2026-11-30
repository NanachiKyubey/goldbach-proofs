import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_109 : runCountDp18.go (bins18For 4) (109 - 108) (108 + 1) c_108 = c_109 := by decide +kernel

theorem cstep_110 : runCountDp18.go (bins18For 4) (110 - 109) (109 + 1) c_109 = c_110 := by decide +kernel

theorem cstep_111 : runCountDp18.go (bins18For 4) (111 - 110) (110 + 1) c_110 = c_111 := by decide +kernel

theorem cstep_112 : runCountDp18.go (bins18For 4) (112 - 111) (111 + 1) c_111 = c_112 := by decide +kernel

theorem cstep_113 : runCountDp18.go (bins18For 4) (113 - 112) (112 + 1) c_112 = c_113 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
