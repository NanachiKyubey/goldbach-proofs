import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_163 : runGapDp18.go (bins18For 8) 982 (163 - 162) (162 + 1) g_162 = g_163 := by decide +kernel

theorem gstep_164 : runGapDp18.go (bins18For 8) 982 (164 - 163) (163 + 1) g_163 = g_164 := by decide +kernel

theorem gstep_165 : runGapDp18.go (bins18For 8) 982 (165 - 164) (164 + 1) g_164 = g_165 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
