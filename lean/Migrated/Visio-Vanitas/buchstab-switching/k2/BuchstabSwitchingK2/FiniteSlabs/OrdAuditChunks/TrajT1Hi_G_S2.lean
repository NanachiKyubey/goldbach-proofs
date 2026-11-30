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

theorem grstep_2_1 : addGapBin18.loopR g_1 2 (1 + gpref_2_0.length) gseg_2_1 gr_2_0 = gr_2_1 := by decide +kernel
theorem gnonempty_2 : g_1.1.isEmpty = false := by decide
theorem gactive_2 : (1962 / 2 == 0 || ((bins18For 1 2).smallPrimes.isEmpty && bleInt (bins18For 1 2).restMassHi 0)) = false := by decide
theorem gsurv_2 : bleInt (bins18For 1 2).survLo18 0 = false := by decide
theorem gcoeffs_2 : (binElemCoeffs18 (bins18For 1 2) (1962 / 2)).tail = gpref_2_1 := by decide +kernel
theorem gfin_2 : (gr_2_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 2).survLo18, gr_2_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 2).survLo18) = g_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
