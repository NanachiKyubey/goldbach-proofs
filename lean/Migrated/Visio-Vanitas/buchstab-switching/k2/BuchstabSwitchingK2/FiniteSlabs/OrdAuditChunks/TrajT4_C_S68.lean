import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem cstep_104 : runCountDp18.go (bins18For 4) (104 - 103) (103 + 1) c_103 = c_104 := by decide +kernel

theorem cstep_105 : runCountDp18.go (bins18For 4) (105 - 104) (104 + 1) c_104 = c_105 := by decide +kernel

theorem cstep_106 : runCountDp18.go (bins18For 4) (106 - 105) (105 + 1) c_105 = c_106 := by decide +kernel

theorem cstep_107 : runCountDp18.go (bins18For 4) (107 - 106) (106 + 1) c_106 = c_107 := by decide +kernel

theorem cstep_108 : runCountDp18.go (bins18For 4) (108 - 107) (107 + 1) c_107 = c_108 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
