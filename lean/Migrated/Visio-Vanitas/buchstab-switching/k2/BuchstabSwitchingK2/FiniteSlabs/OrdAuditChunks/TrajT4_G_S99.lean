import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_122 : runGapDp18.go (bins18For 4) 745 (122 - 120) (120 + 1) g_120 = g_122 := by decide +kernel

theorem gstep_124 : runGapDp18.go (bins18For 4) 745 (124 - 122) (122 + 1) g_122 = g_124 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
