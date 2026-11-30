import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_110 : runGapDp18.go (bins18For 4) 745 (110 - 109) (109 + 1) g_109 = g_110 := by decide +kernel

theorem gstep_111 : runGapDp18.go (bins18For 4) 745 (111 - 110) (110 + 1) g_110 = g_111 := by decide +kernel

theorem gstep_112 : runGapDp18.go (bins18For 4) 745 (112 - 111) (111 + 1) g_111 = g_112 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
