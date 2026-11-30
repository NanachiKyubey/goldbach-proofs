import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D124

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_147_2 : addGapBin18.loopR g_146 147 (1 + gpref_147_1.length) gseg_147_2 gr_147_1 = gr_147_2 := by decide +kernel
theorem gnonempty_147 : g_146.1.isEmpty = false := by decide
theorem gactive_147 : (1962 / 147 == 0 || ((bins18For 1 147).smallPrimes.isEmpty && bleInt (bins18For 1 147).restMassHi 0)) = false := by decide
theorem gsurv_147 : bleInt (bins18For 1 147).survLo18 0 = false := by decide
theorem gcoeffs_147 : (binElemCoeffs18 (bins18For 1 147) (1962 / 147)).tail = gpref_147_2 := by decide +kernel
theorem gfin_147 : (gr_147_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 147).survLo18, gr_147_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 147).survLo18) = g_147 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
