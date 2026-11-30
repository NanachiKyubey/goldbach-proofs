import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_4_3 : addGapBin18.loopR g_3 4 (1 + gpref_4_2.length) gseg_4_3 gr_4_2 = gr_4_3 := by decide +kernel
theorem gnonempty_4 : g_3.1.isEmpty = false := by decide
theorem gactive_4 : (1962 / 4 == 0 || ((bins18For 1 4).smallPrimes.isEmpty && bleInt (bins18For 1 4).restMassHi 0)) = false := by decide
theorem gsurv_4 : bleInt (bins18For 1 4).survLo18 0 = false := by decide
theorem gcoeffs_4 : (binElemCoeffs18 (bins18For 1 4) (1962 / 4)).tail = gpref_4_3 := by decide +kernel
theorem gfin_4 : (gr_4_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 4).survLo18, gr_4_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 4).survLo18) = g_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
