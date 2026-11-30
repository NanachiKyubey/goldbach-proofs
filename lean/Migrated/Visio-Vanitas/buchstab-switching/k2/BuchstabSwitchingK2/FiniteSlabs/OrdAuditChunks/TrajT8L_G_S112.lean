import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_126 : runGapDp18.go (bins18For 8) 982 (126 - 125) (125 + 1) g_125 = g_126 := by decide +kernel

theorem gstep_127 : runGapDp18.go (bins18For 8) 982 (127 - 126) (126 + 1) g_126 = g_127 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
