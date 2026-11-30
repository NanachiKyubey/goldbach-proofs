import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D102
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D103

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_88_4 : addGapBin18.loopR g_87 88 (1 + gpref_88_3.length) gseg_88_4 gr_88_3 = gr_88_4 := by decide +kernel
theorem gnonempty_88 : g_87.1.isEmpty = false := by decide
theorem gactive_88 : (1962 / 88 == 0 || ((bins18For 1 88).smallPrimes.isEmpty && bleInt (bins18For 1 88).restMassHi 0)) = false := by decide
theorem gsurv_88 : bleInt (bins18For 1 88).survLo18 0 = false := by decide
theorem gcoeffs_88 : (binElemCoeffs18 (bins18For 1 88) (1962 / 88)).tail = gpref_88_4 := by decide +kernel
theorem gfin_88 : (gr_88_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 88).survLo18, gr_88_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 88).survLo18) = g_88 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
