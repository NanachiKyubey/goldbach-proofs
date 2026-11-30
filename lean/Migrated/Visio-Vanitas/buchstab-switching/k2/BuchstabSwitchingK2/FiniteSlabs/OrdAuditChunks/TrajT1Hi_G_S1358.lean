import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D125

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_153_1 : addGapBin18.loopR g_152 153 (1 + gpref_153_0.length) gseg_153_1 gr_153_0 = gr_153_1 := by decide +kernel
theorem gnonempty_153 : g_152.1.isEmpty = false := by decide
theorem gactive_153 : (1962 / 153 == 0 || ((bins18For 1 153).smallPrimes.isEmpty && bleInt (bins18For 1 153).restMassHi 0)) = false := by decide
theorem gsurv_153 : bleInt (bins18For 1 153).survLo18 0 = false := by decide
theorem gcoeffs_153 : (binElemCoeffs18 (bins18For 1 153) (1962 / 153)).tail = gpref_153_1 := by decide +kernel
theorem gfin_153 : (gr_153_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 153).survLo18, gr_153_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 153).survLo18) = g_153 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
