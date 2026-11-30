import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_23_3 : addGapBin18.loopR g_22 23 (1 + gpref_23_2.length) gseg_23_3 gr_23_2 = gr_23_3 := by decide +kernel
theorem gnonempty_23 : g_22.1.isEmpty = false := by decide
theorem gactive_23 : (961 / 23 == 0 || ((bins18For 2 23).smallPrimes.isEmpty && bleInt (bins18For 2 23).restMassHi 0)) = false := by decide
theorem gsurv_23 : bleInt (bins18For 2 23).survLo18 0 = false := by decide
theorem gcoeffs_23 : (binElemCoeffs18 (bins18For 2 23) (961 / 23)).tail = gpref_23_3 := by decide +kernel
theorem gfin_23 : (gr_23_3.1.map fun v => ceilDiv (v * S28) (bins18For 2 23).survLo18, gr_23_3.2.map fun v => ceilDiv (v * S28) (bins18For 2 23).survLo18) = g_23 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
