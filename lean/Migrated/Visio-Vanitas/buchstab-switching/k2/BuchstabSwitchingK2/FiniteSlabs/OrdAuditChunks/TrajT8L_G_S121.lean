import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_144 : runGapDp18.go (bins18For 8) 982 (144 - 143) (143 + 1) g_143 = g_144 := by decide +kernel

theorem gstep_145 : runGapDp18.go (bins18For 8) 982 (145 - 144) (144 + 1) g_144 = g_145 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
