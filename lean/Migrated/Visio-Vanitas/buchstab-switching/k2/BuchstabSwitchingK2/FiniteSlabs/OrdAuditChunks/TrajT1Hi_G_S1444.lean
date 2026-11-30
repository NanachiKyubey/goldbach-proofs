import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D136

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_196_1 : addGapBin18.loopR g_195 196 (1 + gpref_196_0.length) gseg_196_1 gr_196_0 = gr_196_1 := by decide +kernel
theorem gnonempty_196 : g_195.1.isEmpty = false := by decide
theorem gactive_196 : (1962 / 196 == 0 || ((bins18For 1 196).smallPrimes.isEmpty && bleInt (bins18For 1 196).restMassHi 0)) = false := by decide
theorem gsurv_196 : bleInt (bins18For 1 196).survLo18 0 = false := by decide
theorem gcoeffs_196 : (binElemCoeffs18 (bins18For 1 196) (1962 / 196)).tail = gpref_196_1 := by decide +kernel
theorem gfin_196 : (gr_196_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 196).survLo18, gr_196_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 196).survLo18) = g_196 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
