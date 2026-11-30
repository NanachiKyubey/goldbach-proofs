import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_160 : runGapDp18.go (bins18For 8) 982 (160 - 159) (159 + 1) g_159 = g_160 := by decide +kernel

theorem gstep_161 : runGapDp18.go (bins18For 8) 982 (161 - 160) (160 + 1) g_160 = g_161 := by decide +kernel

theorem gstep_162 : runGapDp18.go (bins18For 8) 982 (162 - 161) (161 + 1) g_161 = g_162 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
