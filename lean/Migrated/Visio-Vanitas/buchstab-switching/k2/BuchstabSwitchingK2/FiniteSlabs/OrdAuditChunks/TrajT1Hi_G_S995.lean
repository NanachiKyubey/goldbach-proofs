import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D87

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_60_6 : addGapBin18.loopR g_59 60 (1 + gpref_60_5.length) gseg_60_6 gr_60_5 = gr_60_6 := by decide +kernel
theorem gnonempty_60 : g_59.1.isEmpty = false := by decide
theorem gactive_60 : (1962 / 60 == 0 || ((bins18For 1 60).smallPrimes.isEmpty && bleInt (bins18For 1 60).restMassHi 0)) = false := by decide
theorem gsurv_60 : bleInt (bins18For 1 60).survLo18 0 = false := by decide
theorem gcoeffs_60 : (binElemCoeffs18 (bins18For 1 60) (1962 / 60)).tail = gpref_60_6 := by decide +kernel
theorem gfin_60 : (gr_60_6.1.map fun v => ceilDiv (v * S28) (bins18For 1 60).survLo18, gr_60_6.2.map fun v => ceilDiv (v * S28) (bins18For 1 60).survLo18) = g_60 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
