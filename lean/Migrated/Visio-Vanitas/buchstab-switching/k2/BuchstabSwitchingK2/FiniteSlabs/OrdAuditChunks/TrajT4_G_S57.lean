import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_50 : runGapDp18.go (bins18For 4) 745 (50 - 49) (49 + 1) g_49 = g_50 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
