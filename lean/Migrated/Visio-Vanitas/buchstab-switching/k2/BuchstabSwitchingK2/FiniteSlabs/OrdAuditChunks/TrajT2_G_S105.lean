import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_31_1 : addGapBin18.loopR g_30 31 (1 + gpref_31_0.length) gseg_31_1 gr_31_0 = gr_31_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
