import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_138 : runGapDp18.go (bins18For 8) 982 (138 - 137) (137 + 1) g_137 = g_138 := by decide +kernel

theorem gstep_139 : runGapDp18.go (bins18For 8) 982 (139 - 138) (138 + 1) g_138 = g_139 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
