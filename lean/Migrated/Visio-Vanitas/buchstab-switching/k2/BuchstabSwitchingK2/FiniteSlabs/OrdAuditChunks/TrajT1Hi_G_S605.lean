import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D51
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D52

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_24_14 : addGapBin18.loopR g_23 24 (1 + gpref_24_13.length) gseg_24_14 gr_24_13 = gr_24_14 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
