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

theorem grstep_220_1 : addGapBin18.loopR g_219 220 (1 + gpref_220_0.length) gseg_220_1 gr_220_0 = gr_220_1 := by decide +kernel
theorem gnonempty_220 : g_219.1.isEmpty = false := by decide
theorem gactive_220 : (1962 / 220 == 0 || ((bins18For 1 220).smallPrimes.isEmpty && bleInt (bins18For 1 220).restMassHi 0)) = false := by decide
theorem gsurv_220 : bleInt (bins18For 1 220).survLo18 0 = false := by decide
theorem gcoeffs_220 : (binElemCoeffs18 (bins18For 1 220) (1962 / 220)).tail = gpref_220_1 := by decide +kernel
theorem gfin_220 : (gr_220_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 220).survLo18, gr_220_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 220).survLo18) = g_220 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
