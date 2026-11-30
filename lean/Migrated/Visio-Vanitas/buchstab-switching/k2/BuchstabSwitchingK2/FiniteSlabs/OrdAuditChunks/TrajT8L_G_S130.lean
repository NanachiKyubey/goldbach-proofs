import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_169 : runGapDp18.go (bins18For 8) 982 (169 - 168) (168 + 1) g_168 = g_169 := by decide +kernel

theorem gstep_170 : runGapDp18.go (bins18For 8) 982 (170 - 169) (169 + 1) g_169 = g_170 := by decide +kernel

theorem gstep_171 : runGapDp18.go (bins18For 8) 982 (171 - 170) (170 + 1) g_170 = g_171 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
