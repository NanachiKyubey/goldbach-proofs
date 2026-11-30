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

theorem grstep_25_1 : addGapBin18.loopR g_24 25 (1 + gpref_25_0.length) gseg_25_1 gr_25_0 = gr_25_1 := by decide +kernel
theorem gnonempty_25 : g_24.1.isEmpty = false := by decide
theorem gactive_25 : (745 / 25 == 0 || ((bins18For 4 25).smallPrimes.isEmpty && bleInt (bins18For 4 25).restMassHi 0)) = false := by decide
theorem gsurv_25 : bleInt (bins18For 4 25).survLo18 0 = false := by decide
theorem gcoeffs_25 : (binElemCoeffs18 (bins18For 4 25) (745 / 25)).tail = gpref_25_1 := by decide +kernel
theorem gfin_25 : (gr_25_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 25).survLo18, gr_25_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 25).survLo18) = g_25 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
