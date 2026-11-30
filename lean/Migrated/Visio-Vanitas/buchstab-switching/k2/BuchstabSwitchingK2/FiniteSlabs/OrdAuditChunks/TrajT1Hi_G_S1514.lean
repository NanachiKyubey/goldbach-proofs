import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D145

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_231_1 : addGapBin18.loopR g_230 231 (1 + gpref_231_0.length) gseg_231_1 gr_231_0 = gr_231_1 := by decide +kernel
theorem gnonempty_231 : g_230.1.isEmpty = false := by decide
theorem gactive_231 : (1962 / 231 == 0 || ((bins18For 1 231).smallPrimes.isEmpty && bleInt (bins18For 1 231).restMassHi 0)) = false := by decide
theorem gsurv_231 : bleInt (bins18For 1 231).survLo18 0 = false := by decide
theorem gcoeffs_231 : (binElemCoeffs18 (bins18For 1 231) (1962 / 231)).tail = gpref_231_1 := by decide +kernel
theorem gfin_231 : (gr_231_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 231).survLo18, gr_231_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 231).survLo18) = g_231 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
