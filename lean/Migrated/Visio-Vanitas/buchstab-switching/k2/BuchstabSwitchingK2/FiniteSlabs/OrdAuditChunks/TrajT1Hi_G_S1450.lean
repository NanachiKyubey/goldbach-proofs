import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D137

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_199_1 : addGapBin18.loopR g_198 199 (1 + gpref_199_0.length) gseg_199_1 gr_199_0 = gr_199_1 := by decide +kernel
theorem gnonempty_199 : g_198.1.isEmpty = false := by decide
theorem gactive_199 : (1962 / 199 == 0 || ((bins18For 1 199).smallPrimes.isEmpty && bleInt (bins18For 1 199).restMassHi 0)) = false := by decide
theorem gsurv_199 : bleInt (bins18For 1 199).survLo18 0 = false := by decide
theorem gcoeffs_199 : (binElemCoeffs18 (bins18For 1 199) (1962 / 199)).tail = gpref_199_1 := by decide +kernel
theorem gfin_199 : (gr_199_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 199).survLo18, gr_199_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 199).survLo18) = g_199 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
