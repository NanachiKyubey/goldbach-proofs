import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D17
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem gstep_106 : runGapDp18.go (bins18For 2) 961 (106 - 105) (105 + 1) g_105 = g_106 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
