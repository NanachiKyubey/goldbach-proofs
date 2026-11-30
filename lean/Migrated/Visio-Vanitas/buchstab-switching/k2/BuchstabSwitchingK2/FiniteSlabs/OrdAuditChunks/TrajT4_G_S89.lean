import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_91 : runGapDp18.go (bins18For 4) 745 (91 - 90) (90 + 1) g_90 = g_91 := by decide +kernel

theorem gstep_92 : runGapDp18.go (bins18For 4) 745 (92 - 91) (91 + 1) g_91 = g_92 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
