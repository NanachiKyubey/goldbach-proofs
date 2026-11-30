import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_154 : runGapDp18.go (bins18For 8) 982 (154 - 153) (153 + 1) g_153 = g_154 := by decide +kernel

theorem gstep_155 : runGapDp18.go (bins18For 8) 982 (155 - 154) (154 + 1) g_154 = g_155 := by decide +kernel

theorem gstep_156 : runGapDp18.go (bins18For 8) 982 (156 - 155) (155 + 1) g_155 = g_156 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
