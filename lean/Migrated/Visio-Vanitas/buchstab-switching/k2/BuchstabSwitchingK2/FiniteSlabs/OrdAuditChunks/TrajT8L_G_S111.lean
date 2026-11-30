import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_124 : runGapDp18.go (bins18For 8) 982 (124 - 123) (123 + 1) g_123 = g_124 := by decide +kernel

theorem gstep_125 : runGapDp18.go (bins18For 8) 982 (125 - 124) (124 + 1) g_124 = g_125 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
