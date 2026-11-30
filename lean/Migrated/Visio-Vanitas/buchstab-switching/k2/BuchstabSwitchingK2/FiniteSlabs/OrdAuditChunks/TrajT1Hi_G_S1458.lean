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

theorem grstep_203_1 : addGapBin18.loopR g_202 203 (1 + gpref_203_0.length) gseg_203_1 gr_203_0 = gr_203_1 := by decide +kernel
theorem gnonempty_203 : g_202.1.isEmpty = false := by decide
theorem gactive_203 : (1962 / 203 == 0 || ((bins18For 1 203).smallPrimes.isEmpty && bleInt (bins18For 1 203).restMassHi 0)) = false := by decide
theorem gsurv_203 : bleInt (bins18For 1 203).survLo18 0 = false := by decide
theorem gcoeffs_203 : (binElemCoeffs18 (bins18For 1 203) (1962 / 203)).tail = gpref_203_1 := by decide +kernel
theorem gfin_203 : (gr_203_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 203).survLo18, gr_203_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 203).survLo18) = g_203 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
