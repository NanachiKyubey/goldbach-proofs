import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_12_1 : addGapBin18.loopR g_11 12 (1 + gpref_12_0.length) gseg_12_1 gr_12_0 = gr_12_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
