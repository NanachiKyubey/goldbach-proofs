import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_166 : runGapDp18.go (bins18For 8) 982 (166 - 165) (165 + 1) g_165 = g_166 := by decide +kernel

theorem gstep_167 : runGapDp18.go (bins18For 8) 982 (167 - 166) (166 + 1) g_166 = g_167 := by decide +kernel

theorem gstep_168 : runGapDp18.go (bins18For 8) 982 (168 - 167) (167 + 1) g_167 = g_168 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
