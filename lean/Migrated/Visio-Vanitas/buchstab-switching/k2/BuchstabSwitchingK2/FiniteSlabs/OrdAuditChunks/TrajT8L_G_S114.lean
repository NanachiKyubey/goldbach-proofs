import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_130 : runGapDp18.go (bins18For 8) 982 (130 - 129) (129 + 1) g_129 = g_130 := by decide +kernel

theorem gstep_131 : runGapDp18.go (bins18For 8) 982 (131 - 130) (130 + 1) g_130 = g_131 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
