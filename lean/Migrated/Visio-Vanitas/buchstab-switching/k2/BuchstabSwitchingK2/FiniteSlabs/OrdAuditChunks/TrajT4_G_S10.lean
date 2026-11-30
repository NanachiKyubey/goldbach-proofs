import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_23_1 : addGapBin18.loopR g_22 23 (1 + gpref_23_0.length) gseg_23_1 gr_23_0 = gr_23_1 := by decide +kernel
theorem gnonempty_23 : g_22.1.isEmpty = false := by decide
theorem gactive_23 : (745 / 23 == 0 || ((bins18For 4 23).smallPrimes.isEmpty && bleInt (bins18For 4 23).restMassHi 0)) = false := by decide
theorem gsurv_23 : bleInt (bins18For 4 23).survLo18 0 = false := by decide
theorem gcoeffs_23 : (binElemCoeffs18 (bins18For 4 23) (745 / 23)).tail = gpref_23_1 := by decide +kernel
theorem gfin_23 : (gr_23_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 23).survLo18, gr_23_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 23).survLo18) = g_23 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
