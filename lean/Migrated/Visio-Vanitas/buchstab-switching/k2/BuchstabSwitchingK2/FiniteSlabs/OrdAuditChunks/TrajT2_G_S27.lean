import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_14_4 : addGapBin18.loopR g_13 14 (1 + gpref_14_3.length) gseg_14_4 gr_14_3 = gr_14_4 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
