import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_7_37 : addGapBin18.loopR g_6 7 (1 + gpref_7_36.length) gseg_7_37 gr_7_36 = gr_7_37 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
