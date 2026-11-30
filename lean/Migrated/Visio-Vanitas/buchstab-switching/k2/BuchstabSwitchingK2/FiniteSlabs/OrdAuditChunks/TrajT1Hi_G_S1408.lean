import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D131
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D132

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_178_1 : addGapBin18.loopR g_177 178 (1 + gpref_178_0.length) gseg_178_1 gr_178_0 = gr_178_1 := by decide +kernel
theorem gnonempty_178 : g_177.1.isEmpty = false := by decide
theorem gactive_178 : (1962 / 178 == 0 || ((bins18For 1 178).smallPrimes.isEmpty && bleInt (bins18For 1 178).restMassHi 0)) = false := by decide
theorem gsurv_178 : bleInt (bins18For 1 178).survLo18 0 = false := by decide
theorem gcoeffs_178 : (binElemCoeffs18 (bins18For 1 178) (1962 / 178)).tail = gpref_178_1 := by decide +kernel
theorem gfin_178 : (gr_178_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 178).survLo18, gr_178_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 178).survLo18) = g_178 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
