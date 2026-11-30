import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_140 : runGapDp18.go (bins18For 8) 982 (140 - 139) (139 + 1) g_139 = g_140 := by decide +kernel

theorem gstep_141 : runGapDp18.go (bins18For 8) 982 (141 - 140) (140 + 1) g_140 = g_141 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
