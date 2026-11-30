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

theorem grstep_188_1 : addGapBin18.loopR g_187 188 (1 + gpref_188_0.length) gseg_188_1 gr_188_0 = gr_188_1 := by decide +kernel
theorem gnonempty_188 : g_187.1.isEmpty = false := by decide
theorem gactive_188 : (1962 / 188 == 0 || ((bins18For 1 188).smallPrimes.isEmpty && bleInt (bins18For 1 188).restMassHi 0)) = false := by decide
theorem gsurv_188 : bleInt (bins18For 1 188).survLo18 0 = false := by decide
theorem gcoeffs_188 : (binElemCoeffs18 (bins18For 1 188) (1962 / 188)).tail = gpref_188_1 := by decide +kernel
theorem gfin_188 : (gr_188_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 188).survLo18, gr_188_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 188).survLo18) = g_188 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
