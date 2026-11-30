import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D108

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_101_3 : addGapBin18.loopR g_100 101 (1 + gpref_101_2.length) gseg_101_3 gr_101_2 = gr_101_3 := by decide +kernel
theorem gnonempty_101 : g_100.1.isEmpty = false := by decide
theorem gactive_101 : (1962 / 101 == 0 || ((bins18For 1 101).smallPrimes.isEmpty && bleInt (bins18For 1 101).restMassHi 0)) = false := by decide
theorem gsurv_101 : bleInt (bins18For 1 101).survLo18 0 = false := by decide
theorem gcoeffs_101 : (binElemCoeffs18 (bins18For 1 101) (1962 / 101)).tail = gpref_101_3 := by decide +kernel
theorem gfin_101 : (gr_101_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 101).survLo18, gr_101_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 101).survLo18) = g_101 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
