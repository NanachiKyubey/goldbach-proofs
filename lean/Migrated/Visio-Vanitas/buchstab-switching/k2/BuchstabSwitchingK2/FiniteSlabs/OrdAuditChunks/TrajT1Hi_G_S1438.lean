import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D135

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_193_1 : addGapBin18.loopR g_192 193 (1 + gpref_193_0.length) gseg_193_1 gr_193_0 = gr_193_1 := by decide +kernel
theorem gnonempty_193 : g_192.1.isEmpty = false := by decide
theorem gactive_193 : (1962 / 193 == 0 || ((bins18For 1 193).smallPrimes.isEmpty && bleInt (bins18For 1 193).restMassHi 0)) = false := by decide
theorem gsurv_193 : bleInt (bins18For 1 193).survLo18 0 = false := by decide
theorem gcoeffs_193 : (binElemCoeffs18 (bins18For 1 193) (1962 / 193)).tail = gpref_193_1 := by decide +kernel
theorem gfin_193 : (gr_193_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 193).survLo18, gr_193_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 193).survLo18) = g_193 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
