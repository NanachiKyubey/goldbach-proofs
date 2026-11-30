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

theorem grstep_22_4 : addGapBin18.loopR g_21 22 (1 + gpref_22_3.length) gseg_22_4 gr_22_3 = gr_22_4 := by decide +kernel
theorem gnonempty_22 : g_21.1.isEmpty = false := by decide
theorem gactive_22 : (961 / 22 == 0 || ((bins18For 2 22).smallPrimes.isEmpty && bleInt (bins18For 2 22).restMassHi 0)) = false := by decide
theorem gsurv_22 : bleInt (bins18For 2 22).survLo18 0 = false := by decide
theorem gcoeffs_22 : (binElemCoeffs18 (bins18For 2 22) (961 / 22)).tail = gpref_22_4 := by decide +kernel
theorem gfin_22 : (gr_22_4.1.map fun v => ceilDiv (v * S28) (bins18For 2 22).survLo18, gr_22_4.2.map fun v => ceilDiv (v * S28) (bins18For 2 22).survLo18) = g_22 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
