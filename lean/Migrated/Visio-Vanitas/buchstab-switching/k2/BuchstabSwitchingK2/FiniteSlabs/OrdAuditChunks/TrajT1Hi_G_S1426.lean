import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D134

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_187_1 : addGapBin18.loopR g_186 187 (1 + gpref_187_0.length) gseg_187_1 gr_187_0 = gr_187_1 := by decide +kernel
theorem gnonempty_187 : g_186.1.isEmpty = false := by decide
theorem gactive_187 : (1962 / 187 == 0 || ((bins18For 1 187).smallPrimes.isEmpty && bleInt (bins18For 1 187).restMassHi 0)) = false := by decide
theorem gsurv_187 : bleInt (bins18For 1 187).survLo18 0 = false := by decide
theorem gcoeffs_187 : (binElemCoeffs18 (bins18For 1 187) (1962 / 187)).tail = gpref_187_1 := by decide +kernel
theorem gfin_187 : (gr_187_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 187).survLo18, gr_187_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 187).survLo18) = g_187 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
