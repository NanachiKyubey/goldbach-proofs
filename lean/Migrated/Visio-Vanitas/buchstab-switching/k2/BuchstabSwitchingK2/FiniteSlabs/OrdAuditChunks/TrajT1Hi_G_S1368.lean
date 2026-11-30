import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D126
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D127

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_158_1 : addGapBin18.loopR g_157 158 (1 + gpref_158_0.length) gseg_158_1 gr_158_0 = gr_158_1 := by decide +kernel
theorem gnonempty_158 : g_157.1.isEmpty = false := by decide
theorem gactive_158 : (1962 / 158 == 0 || ((bins18For 1 158).smallPrimes.isEmpty && bleInt (bins18For 1 158).restMassHi 0)) = false := by decide
theorem gsurv_158 : bleInt (bins18For 1 158).survLo18 0 = false := by decide
theorem gcoeffs_158 : (binElemCoeffs18 (bins18For 1 158) (1962 / 158)).tail = gpref_158_1 := by decide +kernel
theorem gfin_158 : (gr_158_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 158).survLo18, gr_158_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 158).survLo18) = g_158 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
