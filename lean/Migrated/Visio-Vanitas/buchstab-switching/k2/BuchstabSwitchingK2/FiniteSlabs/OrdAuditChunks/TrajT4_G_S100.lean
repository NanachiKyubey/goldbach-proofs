import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_126 : runGapDp18.go (bins18For 4) 745 (126 - 124) (124 + 1) g_124 = g_126 := by decide +kernel

theorem gstep_128 : runGapDp18.go (bins18For 4) 745 (128 - 126) (126 + 1) g_126 = g_128 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
