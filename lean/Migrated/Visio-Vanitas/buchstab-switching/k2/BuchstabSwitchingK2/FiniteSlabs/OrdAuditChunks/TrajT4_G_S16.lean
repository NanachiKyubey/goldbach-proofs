import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_26_1 : addGapBin18.loopR g_25 26 (1 + gpref_26_0.length) gseg_26_1 gr_26_0 = gr_26_1 := by decide +kernel
theorem gnonempty_26 : g_25.1.isEmpty = false := by decide
theorem gactive_26 : (745 / 26 == 0 || ((bins18For 4 26).smallPrimes.isEmpty && bleInt (bins18For 4 26).restMassHi 0)) = false := by decide
theorem gsurv_26 : bleInt (bins18For 4 26).survLo18 0 = false := by decide
theorem gcoeffs_26 : (binElemCoeffs18 (bins18For 4 26) (745 / 26)).tail = gpref_26_1 := by decide +kernel
theorem gfin_26 : (gr_26_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 26).survLo18, gr_26_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 26).survLo18) = g_26 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
