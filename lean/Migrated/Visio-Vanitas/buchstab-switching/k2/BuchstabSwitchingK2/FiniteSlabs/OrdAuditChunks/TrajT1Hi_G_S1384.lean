import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D128
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D129

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_166_1 : addGapBin18.loopR g_165 166 (1 + gpref_166_0.length) gseg_166_1 gr_166_0 = gr_166_1 := by decide +kernel
theorem gnonempty_166 : g_165.1.isEmpty = false := by decide
theorem gactive_166 : (1962 / 166 == 0 || ((bins18For 1 166).smallPrimes.isEmpty && bleInt (bins18For 1 166).restMassHi 0)) = false := by decide
theorem gsurv_166 : bleInt (bins18For 1 166).survLo18 0 = false := by decide
theorem gcoeffs_166 : (binElemCoeffs18 (bins18For 1 166) (1962 / 166)).tail = gpref_166_1 := by decide +kernel
theorem gfin_166 : (gr_166_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 166).survLo18, gr_166_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 166).survLo18) = g_166 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
