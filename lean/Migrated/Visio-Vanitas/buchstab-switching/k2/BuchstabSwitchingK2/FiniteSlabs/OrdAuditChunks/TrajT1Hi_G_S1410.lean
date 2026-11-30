import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D132

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_179_1 : addGapBin18.loopR g_178 179 (1 + gpref_179_0.length) gseg_179_1 gr_179_0 = gr_179_1 := by decide +kernel
theorem gnonempty_179 : g_178.1.isEmpty = false := by decide
theorem gactive_179 : (1962 / 179 == 0 || ((bins18For 1 179).smallPrimes.isEmpty && bleInt (bins18For 1 179).restMassHi 0)) = false := by decide
theorem gsurv_179 : bleInt (bins18For 1 179).survLo18 0 = false := by decide
theorem gcoeffs_179 : (binElemCoeffs18 (bins18For 1 179) (1962 / 179)).tail = gpref_179_1 := by decide +kernel
theorem gfin_179 : (gr_179_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 179).survLo18, gr_179_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 179).survLo18) = g_179 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
