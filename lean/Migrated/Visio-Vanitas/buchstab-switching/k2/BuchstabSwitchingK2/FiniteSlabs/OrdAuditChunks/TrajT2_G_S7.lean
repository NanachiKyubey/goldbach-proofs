import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_10_1 : addGapBin18.loopR g_9 10 (1 + gpref_10_0.length) gseg_10_1 gr_10_0 = gr_10_1 := by decide +kernel
theorem gnonempty_10 : g_9.1.isEmpty = false := by decide
theorem gactive_10 : (961 / 10 == 0 || ((bins18For 2 10).smallPrimes.isEmpty && bleInt (bins18For 2 10).restMassHi 0)) = false := by decide
theorem gsurv_10 : bleInt (bins18For 2 10).survLo18 0 = false := by decide
theorem gcoeffs_10 : (binElemCoeffs18 (bins18For 2 10) (961 / 10)).tail = gpref_10_1 := by decide +kernel
theorem gfin_10 : (gr_10_1.1.map fun v => ceilDiv (v * S28) (bins18For 2 10).survLo18, gr_10_1.2.map fun v => ceilDiv (v * S28) (bins18For 2 10).survLo18) = g_10 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
