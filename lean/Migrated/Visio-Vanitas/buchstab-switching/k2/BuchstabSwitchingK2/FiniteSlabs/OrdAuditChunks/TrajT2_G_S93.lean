import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_27_2 : addGapBin18.loopR g_26 27 (1 + gpref_27_1.length) gseg_27_2 gr_27_1 = gr_27_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
