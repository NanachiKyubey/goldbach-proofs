import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_130 : runGapDp18.go (bins18For 4) 745 (130 - 128) (128 + 1) g_128 = g_130 := by decide +kernel

theorem gstep_132 : runGapDp18.go (bins18For 4) 745 (132 - 130) (130 + 1) g_130 = g_132 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
