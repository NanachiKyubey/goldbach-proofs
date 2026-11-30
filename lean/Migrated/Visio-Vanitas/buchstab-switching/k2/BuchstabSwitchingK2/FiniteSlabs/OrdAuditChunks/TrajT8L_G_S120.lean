import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_142 : runGapDp18.go (bins18For 8) 982 (142 - 141) (141 + 1) g_141 = g_142 := by decide +kernel

theorem gstep_143 : runGapDp18.go (bins18For 8) 982 (143 - 142) (142 + 1) g_142 = g_143 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
