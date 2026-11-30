import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D18
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D19

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem gstep_132 : runGapDp18.go (bins18For 2) 961 (132 - 130) (130 + 1) g_130 = g_132 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
