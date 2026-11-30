import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_16_3 : addGapBin18.loopR g_15 16 (1 + gpref_16_2.length) gseg_16_3 gr_16_2 = gr_16_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
