import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D139

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_209_1 : addGapBin18.loopR g_208 209 (1 + gpref_209_0.length) gseg_209_1 gr_209_0 = gr_209_1 := by decide +kernel
theorem gnonempty_209 : g_208.1.isEmpty = false := by decide
theorem gactive_209 : (1962 / 209 == 0 || ((bins18For 1 209).smallPrimes.isEmpty && bleInt (bins18For 1 209).restMassHi 0)) = false := by decide
theorem gsurv_209 : bleInt (bins18For 1 209).survLo18 0 = false := by decide
theorem gcoeffs_209 : (binElemCoeffs18 (bins18For 1 209) (1962 / 209)).tail = gpref_209_1 := by decide +kernel
theorem gfin_209 : (gr_209_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 209).survLo18, gr_209_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 209).survLo18) = g_209 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
