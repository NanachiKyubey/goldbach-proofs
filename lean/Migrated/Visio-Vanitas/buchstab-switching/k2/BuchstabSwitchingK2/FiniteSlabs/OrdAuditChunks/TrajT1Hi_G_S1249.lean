import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D113

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_115_2 : addGapBin18.loopR g_114 115 (1 + gpref_115_1.length) gseg_115_2 gr_115_1 = gr_115_2 := by decide +kernel
theorem gnonempty_115 : g_114.1.isEmpty = false := by decide
theorem gactive_115 : (1962 / 115 == 0 || ((bins18For 1 115).smallPrimes.isEmpty && bleInt (bins18For 1 115).restMassHi 0)) = false := by decide
theorem gsurv_115 : bleInt (bins18For 1 115).survLo18 0 = false := by decide
theorem gcoeffs_115 : (binElemCoeffs18 (bins18For 1 115) (1962 / 115)).tail = gpref_115_2 := by decide +kernel
theorem gfin_115 : (gr_115_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 115).survLo18, gr_115_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 115).survLo18) = g_115 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
