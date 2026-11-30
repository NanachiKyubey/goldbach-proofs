import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D132

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_181_1 : addGapBin18.loopR g_180 181 (1 + gpref_181_0.length) gseg_181_1 gr_181_0 = gr_181_1 := by decide +kernel
theorem gnonempty_181 : g_180.1.isEmpty = false := by decide
theorem gactive_181 : (1962 / 181 == 0 || ((bins18For 1 181).smallPrimes.isEmpty && bleInt (bins18For 1 181).restMassHi 0)) = false := by decide
theorem gsurv_181 : bleInt (bins18For 1 181).survLo18 0 = false := by decide
theorem gcoeffs_181 : (binElemCoeffs18 (bins18For 1 181) (1962 / 181)).tail = gpref_181_1 := by decide +kernel
theorem gfin_181 : (gr_181_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 181).survLo18, gr_181_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 181).survLo18) = g_181 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
