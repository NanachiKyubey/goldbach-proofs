import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_107 : runGapDp18.go (bins18For 4) 745 (107 - 106) (106 + 1) g_106 = g_107 := by decide +kernel

theorem gstep_108 : runGapDp18.go (bins18For 4) 745 (108 - 107) (107 + 1) g_107 = g_108 := by decide +kernel

theorem gstep_109 : runGapDp18.go (bins18For 4) 745 (109 - 108) (108 + 1) g_108 = g_109 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
