import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_148 : runGapDp18.go (bins18For 8) 982 (148 - 147) (147 + 1) g_147 = g_148 := by decide +kernel

theorem gstep_149 : runGapDp18.go (bins18For 8) 982 (149 - 148) (148 + 1) g_148 = g_149 := by decide +kernel

theorem gstep_150 : runGapDp18.go (bins18For 8) 982 (150 - 149) (149 + 1) g_149 = g_150 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
