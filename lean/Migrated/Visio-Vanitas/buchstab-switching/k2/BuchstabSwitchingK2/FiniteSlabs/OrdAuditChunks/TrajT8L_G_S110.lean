import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_122 : runGapDp18.go (bins18For 8) 982 (122 - 121) (121 + 1) g_121 = g_122 := by decide +kernel

theorem gstep_123 : runGapDp18.go (bins18For 8) 982 (123 - 122) (122 + 1) g_122 = g_123 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
