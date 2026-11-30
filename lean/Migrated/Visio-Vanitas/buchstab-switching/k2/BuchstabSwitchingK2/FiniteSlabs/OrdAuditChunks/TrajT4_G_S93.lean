import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_101 : runGapDp18.go (bins18For 4) 745 (101 - 100) (100 + 1) g_100 = g_101 := by decide +kernel

theorem gstep_102 : runGapDp18.go (bins18For 4) 745 (102 - 101) (101 + 1) g_101 = g_102 := by decide +kernel

theorem gstep_103 : runGapDp18.go (bins18For 4) 745 (103 - 102) (102 + 1) g_102 = g_103 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
