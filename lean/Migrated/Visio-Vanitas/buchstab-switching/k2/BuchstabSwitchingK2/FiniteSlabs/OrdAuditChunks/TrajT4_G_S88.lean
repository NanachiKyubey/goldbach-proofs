import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_89 : runGapDp18.go (bins18For 4) 745 (89 - 88) (88 + 1) g_88 = g_89 := by decide +kernel

theorem gstep_90 : runGapDp18.go (bins18For 4) 745 (90 - 89) (89 + 1) g_89 = g_90 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
