import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D134

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_189_1 : addGapBin18.loopR g_188 189 (1 + gpref_189_0.length) gseg_189_1 gr_189_0 = gr_189_1 := by decide +kernel
theorem gnonempty_189 : g_188.1.isEmpty = false := by decide
theorem gactive_189 : (1962 / 189 == 0 || ((bins18For 1 189).smallPrimes.isEmpty && bleInt (bins18For 1 189).restMassHi 0)) = false := by decide
theorem gsurv_189 : bleInt (bins18For 1 189).survLo18 0 = false := by decide
theorem gcoeffs_189 : (binElemCoeffs18 (bins18For 1 189) (1962 / 189)).tail = gpref_189_1 := by decide +kernel
theorem gfin_189 : (gr_189_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 189).survLo18, gr_189_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 189).survLo18) = g_189 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
