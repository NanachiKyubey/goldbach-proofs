import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem grstep_48_0 : addGapBin18.loopR g_47 48 1 gpref_48_0 g_47 = gr_48_0 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
