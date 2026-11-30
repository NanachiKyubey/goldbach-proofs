import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_172 : runGapDp18.go (bins18For 8) 982 (172 - 171) (171 + 1) g_171 = g_172 := by decide +kernel

theorem gstep_173 : runGapDp18.go (bins18For 8) 982 (173 - 172) (172 + 1) g_172 = g_173 := by decide +kernel

theorem gstep_174 : runGapDp18.go (bins18For 8) 982 (174 - 173) (173 + 1) g_173 = g_174 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
