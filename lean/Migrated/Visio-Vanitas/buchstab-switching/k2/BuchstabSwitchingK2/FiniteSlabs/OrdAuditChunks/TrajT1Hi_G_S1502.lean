import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D143

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_225_1 : addGapBin18.loopR g_224 225 (1 + gpref_225_0.length) gseg_225_1 gr_225_0 = gr_225_1 := by decide +kernel
theorem gnonempty_225 : g_224.1.isEmpty = false := by decide
theorem gactive_225 : (1962 / 225 == 0 || ((bins18For 1 225).smallPrimes.isEmpty && bleInt (bins18For 1 225).restMassHi 0)) = false := by decide
theorem gsurv_225 : bleInt (bins18For 1 225).survLo18 0 = false := by decide
theorem gcoeffs_225 : (binElemCoeffs18 (bins18For 1 225) (1962 / 225)).tail = gpref_225_1 := by decide +kernel
theorem gfin_225 : (gr_225_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 225).survLo18, gr_225_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 225).survLo18) = g_225 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
