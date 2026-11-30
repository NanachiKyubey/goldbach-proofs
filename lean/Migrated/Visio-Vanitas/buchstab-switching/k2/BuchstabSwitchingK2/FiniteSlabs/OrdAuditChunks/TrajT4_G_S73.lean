import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_66 : runGapDp18.go (bins18For 4) 745 (66 - 65) (65 + 1) g_65 = g_66 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
