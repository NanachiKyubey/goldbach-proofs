import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_87 : runGapDp18.go (bins18For 4) 745 (87 - 86) (86 + 1) g_86 = g_87 := by decide +kernel

theorem gstep_88 : runGapDp18.go (bins18For 4) 745 (88 - 87) (87 + 1) g_87 = g_88 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
