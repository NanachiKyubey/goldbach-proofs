import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D122

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_141_2 : addGapBin18.loopR g_140 141 (1 + gpref_141_1.length) gseg_141_2 gr_141_1 = gr_141_2 := by decide +kernel
theorem gnonempty_141 : g_140.1.isEmpty = false := by decide
theorem gactive_141 : (1962 / 141 == 0 || ((bins18For 1 141).smallPrimes.isEmpty && bleInt (bins18For 1 141).restMassHi 0)) = false := by decide
theorem gsurv_141 : bleInt (bins18For 1 141).survLo18 0 = false := by decide
theorem gcoeffs_141 : (binElemCoeffs18 (bins18For 1 141) (1962 / 141)).tail = gpref_141_2 := by decide +kernel
theorem gfin_141 : (gr_141_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 141).survLo18, gr_141_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 141).survLo18) = g_141 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
