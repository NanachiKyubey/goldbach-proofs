import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D138

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_204_1 : addGapBin18.loopR g_203 204 (1 + gpref_204_0.length) gseg_204_1 gr_204_0 = gr_204_1 := by decide +kernel
theorem gnonempty_204 : g_203.1.isEmpty = false := by decide
theorem gactive_204 : (1962 / 204 == 0 || ((bins18For 1 204).smallPrimes.isEmpty && bleInt (bins18For 1 204).restMassHi 0)) = false := by decide
theorem gsurv_204 : bleInt (bins18For 1 204).survLo18 0 = false := by decide
theorem gcoeffs_204 : (binElemCoeffs18 (bins18For 1 204) (1962 / 204)).tail = gpref_204_1 := by decide +kernel
theorem gfin_204 : (gr_204_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 204).survLo18, gr_204_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 204).survLo18) = g_204 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
