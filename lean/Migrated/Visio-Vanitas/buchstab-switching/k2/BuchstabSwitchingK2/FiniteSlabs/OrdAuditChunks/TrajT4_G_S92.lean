import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_98 : runGapDp18.go (bins18For 4) 745 (98 - 97) (97 + 1) g_97 = g_98 := by decide +kernel

theorem gstep_99 : runGapDp18.go (bins18For 4) 745 (99 - 98) (98 + 1) g_98 = g_99 := by decide +kernel

theorem gstep_100 : runGapDp18.go (bins18For 4) 745 (100 - 99) (99 + 1) g_99 = g_100 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
