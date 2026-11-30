import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D128

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_165_1 : addGapBin18.loopR g_164 165 (1 + gpref_165_0.length) gseg_165_1 gr_165_0 = gr_165_1 := by decide +kernel
theorem gnonempty_165 : g_164.1.isEmpty = false := by decide
theorem gactive_165 : (1962 / 165 == 0 || ((bins18For 1 165).smallPrimes.isEmpty && bleInt (bins18For 1 165).restMassHi 0)) = false := by decide
theorem gsurv_165 : bleInt (bins18For 1 165).survLo18 0 = false := by decide
theorem gcoeffs_165 : (binElemCoeffs18 (bins18For 1 165) (1962 / 165)).tail = gpref_165_1 := by decide +kernel
theorem gfin_165 : (gr_165_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 165).survLo18, gr_165_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 165).survLo18) = g_165 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
