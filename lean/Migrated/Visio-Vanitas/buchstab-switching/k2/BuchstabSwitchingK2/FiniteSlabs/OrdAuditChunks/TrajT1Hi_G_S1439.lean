import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D135
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D136

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_194_0 : addGapBin18.loopR g_193 194 1 gpref_194_0 g_193 = gr_194_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
