import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D20
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D21

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem gstep_118 : runGapDp18.go (bins18For 1) 919 (118 - 116) (116 + 1) g_116 = g_118 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
