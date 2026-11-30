import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_80 : runGapDp18.go (bins18For 8) 982 (80 - 79) (79 + 1) g_79 = g_80 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
