import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_104 : runGapDp18.go (bins18For 4) 745 (104 - 103) (103 + 1) g_103 = g_104 := by decide +kernel

theorem gstep_105 : runGapDp18.go (bins18For 4) 745 (105 - 104) (104 + 1) g_104 = g_105 := by decide +kernel

theorem gstep_106 : runGapDp18.go (bins18For 4) 745 (106 - 105) (105 + 1) g_105 = g_106 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
