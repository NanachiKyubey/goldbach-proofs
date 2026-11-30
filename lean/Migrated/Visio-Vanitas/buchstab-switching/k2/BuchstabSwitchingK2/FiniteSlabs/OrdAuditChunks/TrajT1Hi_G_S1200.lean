import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D107
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D108

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_100_3 : addGapBin18.loopR g_99 100 (1 + gpref_100_2.length) gseg_100_3 gr_100_2 = gr_100_3 := by decide +kernel
theorem gnonempty_100 : g_99.1.isEmpty = false := by decide
theorem gactive_100 : (1962 / 100 == 0 || ((bins18For 1 100).smallPrimes.isEmpty && bleInt (bins18For 1 100).restMassHi 0)) = false := by decide
theorem gsurv_100 : bleInt (bins18For 1 100).survLo18 0 = false := by decide
theorem gcoeffs_100 : (binElemCoeffs18 (bins18For 1 100) (1962 / 100)).tail = gpref_100_3 := by decide +kernel
theorem gfin_100 : (gr_100_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 100).survLo18, gr_100_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 100).survLo18) = g_100 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
