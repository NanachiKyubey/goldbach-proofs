import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D136
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D137

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_198_1 : addGapBin18.loopR g_197 198 (1 + gpref_198_0.length) gseg_198_1 gr_198_0 = gr_198_1 := by decide +kernel
theorem gnonempty_198 : g_197.1.isEmpty = false := by decide
theorem gactive_198 : (1962 / 198 == 0 || ((bins18For 1 198).smallPrimes.isEmpty && bleInt (bins18For 1 198).restMassHi 0)) = false := by decide
theorem gsurv_198 : bleInt (bins18For 1 198).survLo18 0 = false := by decide
theorem gcoeffs_198 : (binElemCoeffs18 (bins18For 1 198) (1962 / 198)).tail = gpref_198_1 := by decide +kernel
theorem gfin_198 : (gr_198_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 198).survLo18, gr_198_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 198).survLo18) = g_198 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
