import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D142

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_221_1 : addGapBin18.loopR g_220 221 (1 + gpref_221_0.length) gseg_221_1 gr_221_0 = gr_221_1 := by decide +kernel
theorem gnonempty_221 : g_220.1.isEmpty = false := by decide
theorem gactive_221 : (1962 / 221 == 0 || ((bins18For 1 221).smallPrimes.isEmpty && bleInt (bins18For 1 221).restMassHi 0)) = false := by decide
theorem gsurv_221 : bleInt (bins18For 1 221).survLo18 0 = false := by decide
theorem gcoeffs_221 : (binElemCoeffs18 (bins18For 1 221) (1962 / 221)).tail = gpref_221_1 := by decide +kernel
theorem gfin_221 : (gr_221_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 221).survLo18, gr_221_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 221).survLo18) = g_221 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
