import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem grstep_64_0 : addGapBin18.loopR g_63 64 1 gpref_64_0 g_63 = gr_64_0 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
