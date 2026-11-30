import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_44_0 : addGapBin18.loopR g_43 44 1 gpref_44_0 g_43 = gr_44_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
