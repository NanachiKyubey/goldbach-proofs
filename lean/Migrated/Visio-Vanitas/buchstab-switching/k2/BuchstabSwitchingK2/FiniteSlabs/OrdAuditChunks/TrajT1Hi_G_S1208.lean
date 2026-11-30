import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D108
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D109

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_102_3 : addGapBin18.loopR g_101 102 (1 + gpref_102_2.length) gseg_102_3 gr_102_2 = gr_102_3 := by decide +kernel
theorem gnonempty_102 : g_101.1.isEmpty = false := by decide
theorem gactive_102 : (1962 / 102 == 0 || ((bins18For 1 102).smallPrimes.isEmpty && bleInt (bins18For 1 102).restMassHi 0)) = false := by decide
theorem gsurv_102 : bleInt (bins18For 1 102).survLo18 0 = false := by decide
theorem gcoeffs_102 : (binElemCoeffs18 (bins18For 1 102) (1962 / 102)).tail = gpref_102_3 := by decide +kernel
theorem gfin_102 : (gr_102_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 102).survLo18, gr_102_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 102).survLo18) = g_102 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
