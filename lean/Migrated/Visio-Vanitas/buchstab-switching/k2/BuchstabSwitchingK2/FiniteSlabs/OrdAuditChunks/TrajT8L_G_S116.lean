import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_134 : runGapDp18.go (bins18For 8) 982 (134 - 133) (133 + 1) g_133 = g_134 := by decide +kernel

theorem gstep_135 : runGapDp18.go (bins18For 8) 982 (135 - 134) (134 + 1) g_134 = g_135 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
