import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_93 : runGapDp18.go (bins18For 4) 745 (93 - 92) (92 + 1) g_92 = g_93 := by decide +kernel

theorem gstep_94 : runGapDp18.go (bins18For 4) 745 (94 - 93) (93 + 1) g_93 = g_94 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
