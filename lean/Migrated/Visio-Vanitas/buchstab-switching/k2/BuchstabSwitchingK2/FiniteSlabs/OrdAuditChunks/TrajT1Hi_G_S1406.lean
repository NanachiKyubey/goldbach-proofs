import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D131

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_177_1 : addGapBin18.loopR g_176 177 (1 + gpref_177_0.length) gseg_177_1 gr_177_0 = gr_177_1 := by decide +kernel
theorem gnonempty_177 : g_176.1.isEmpty = false := by decide
theorem gactive_177 : (1962 / 177 == 0 || ((bins18For 1 177).smallPrimes.isEmpty && bleInt (bins18For 1 177).restMassHi 0)) = false := by decide
theorem gsurv_177 : bleInt (bins18For 1 177).survLo18 0 = false := by decide
theorem gcoeffs_177 : (binElemCoeffs18 (bins18For 1 177) (1962 / 177)).tail = gpref_177_1 := by decide +kernel
theorem gfin_177 : (gr_177_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 177).survLo18, gr_177_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 177).survLo18) = g_177 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
