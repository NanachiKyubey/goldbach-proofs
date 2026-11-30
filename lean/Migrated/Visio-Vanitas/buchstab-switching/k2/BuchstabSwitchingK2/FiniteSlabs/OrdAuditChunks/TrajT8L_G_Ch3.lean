import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Ch2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_S131

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem g_174_eq : runGapDp18 (bins18For 8) 174 982 = g_174 := runGapDp18_step (by decide) g_173_eq gstep_174

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
