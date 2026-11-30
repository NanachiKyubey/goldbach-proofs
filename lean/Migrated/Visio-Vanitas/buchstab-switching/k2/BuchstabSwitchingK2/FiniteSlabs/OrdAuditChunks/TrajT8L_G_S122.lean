import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_146 : runGapDp18.go (bins18For 8) 982 (146 - 145) (145 + 1) g_145 = g_146 := by decide +kernel

theorem gstep_147 : runGapDp18.go (bins18For 8) 982 (147 - 146) (146 + 1) g_146 = g_147 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
