import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D112
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D113

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_113_2 : addGapBin18.loopR g_112 113 (1 + gpref_113_1.length) gseg_113_2 gr_113_1 = gr_113_2 := by decide +kernel
theorem gnonempty_113 : g_112.1.isEmpty = false := by decide
theorem gactive_113 : (1962 / 113 == 0 || ((bins18For 1 113).smallPrimes.isEmpty && bleInt (bins18For 1 113).restMassHi 0)) = false := by decide
theorem gsurv_113 : bleInt (bins18For 1 113).survLo18 0 = false := by decide
theorem gcoeffs_113 : (binElemCoeffs18 (bins18For 1 113) (1962 / 113)).tail = gpref_113_2 := by decide +kernel
theorem gfin_113 : (gr_113_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 113).survLo18, gr_113_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 113).survLo18) = g_113 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
