import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_3_1 : addGapBin18.loopR g_2 3 (1 + gpref_3_0.length) gseg_3_1 gr_3_0 = gr_3_1 := by decide +kernel
theorem gnonempty_3 : g_2.1.isEmpty = false := by decide
theorem gactive_3 : (1962 / 3 == 0 || ((bins18For 1 3).smallPrimes.isEmpty && bleInt (bins18For 1 3).restMassHi 0)) = false := by decide
theorem gsurv_3 : bleInt (bins18For 1 3).survLo18 0 = false := by decide
theorem gcoeffs_3 : (binElemCoeffs18 (bins18For 1 3) (1962 / 3)).tail = gpref_3_1 := by decide +kernel
theorem gfin_3 : (gr_3_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 3).survLo18, gr_3_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 3).survLo18) = g_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
