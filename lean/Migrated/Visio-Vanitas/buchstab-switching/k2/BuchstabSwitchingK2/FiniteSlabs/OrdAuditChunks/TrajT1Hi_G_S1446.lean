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

theorem grstep_197_1 : addGapBin18.loopR g_196 197 (1 + gpref_197_0.length) gseg_197_1 gr_197_0 = gr_197_1 := by decide +kernel
theorem gnonempty_197 : g_196.1.isEmpty = false := by decide
theorem gactive_197 : (1962 / 197 == 0 || ((bins18For 1 197).smallPrimes.isEmpty && bleInt (bins18For 1 197).restMassHi 0)) = false := by decide
theorem gsurv_197 : bleInt (bins18For 1 197).survLo18 0 = false := by decide
theorem gcoeffs_197 : (binElemCoeffs18 (bins18For 1 197) (1962 / 197)).tail = gpref_197_1 := by decide +kernel
theorem gfin_197 : (gr_197_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 197).survLo18, gr_197_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 197).survLo18) = g_197 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
