import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_95 : runGapDp18.go (bins18For 4) 745 (95 - 94) (94 + 1) g_94 = g_95 := by decide +kernel

theorem gstep_96 : runGapDp18.go (bins18For 4) 745 (96 - 95) (95 + 1) g_95 = g_96 := by decide +kernel

theorem gstep_97 : runGapDp18.go (bins18For 4) 745 (97 - 96) (96 + 1) g_96 = g_97 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
