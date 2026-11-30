import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D143
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D144

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_226_1 : addGapBin18.loopR g_225 226 (1 + gpref_226_0.length) gseg_226_1 gr_226_0 = gr_226_1 := by decide +kernel
theorem gnonempty_226 : g_225.1.isEmpty = false := by decide
theorem gactive_226 : (1962 / 226 == 0 || ((bins18For 1 226).smallPrimes.isEmpty && bleInt (bins18For 1 226).restMassHi 0)) = false := by decide
theorem gsurv_226 : bleInt (bins18For 1 226).survLo18 0 = false := by decide
theorem gcoeffs_226 : (binElemCoeffs18 (bins18For 1 226) (1962 / 226)).tail = gpref_226_1 := by decide +kernel
theorem gfin_226 : (gr_226_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 226).survLo18, gr_226_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 226).survLo18) = g_226 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
