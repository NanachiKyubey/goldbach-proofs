import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_132 : runGapDp18.go (bins18For 8) 982 (132 - 131) (131 + 1) g_131 = g_132 := by decide +kernel

theorem gstep_133 : runGapDp18.go (bins18For 8) 982 (133 - 132) (132 + 1) g_132 = g_133 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
