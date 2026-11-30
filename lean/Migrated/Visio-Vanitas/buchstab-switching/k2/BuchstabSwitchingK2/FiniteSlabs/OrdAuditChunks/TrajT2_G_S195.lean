import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D15
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem gstep_74 : runGapDp18.go (bins18For 2) 961 (74 - 73) (73 + 1) g_73 = g_74 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
