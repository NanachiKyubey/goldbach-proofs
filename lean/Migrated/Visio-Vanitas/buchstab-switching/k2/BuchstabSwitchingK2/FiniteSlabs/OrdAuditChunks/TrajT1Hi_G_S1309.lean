import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D120

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_135_2 : addGapBin18.loopR g_134 135 (1 + gpref_135_1.length) gseg_135_2 gr_135_1 = gr_135_2 := by decide +kernel
theorem gnonempty_135 : g_134.1.isEmpty = false := by decide
theorem gactive_135 : (1962 / 135 == 0 || ((bins18For 1 135).smallPrimes.isEmpty && bleInt (bins18For 1 135).restMassHi 0)) = false := by decide
theorem gsurv_135 : bleInt (bins18For 1 135).survLo18 0 = false := by decide
theorem gcoeffs_135 : (binElemCoeffs18 (bins18For 1 135) (1962 / 135)).tail = gpref_135_2 := by decide +kernel
theorem gfin_135 : (gr_135_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 135).survLo18, gr_135_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 135).survLo18) = g_135 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
