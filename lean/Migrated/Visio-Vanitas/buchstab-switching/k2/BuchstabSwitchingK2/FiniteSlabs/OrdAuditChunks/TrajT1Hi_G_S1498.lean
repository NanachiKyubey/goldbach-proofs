import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D143

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_223_1 : addGapBin18.loopR g_222 223 (1 + gpref_223_0.length) gseg_223_1 gr_223_0 = gr_223_1 := by decide +kernel
theorem gnonempty_223 : g_222.1.isEmpty = false := by decide
theorem gactive_223 : (1962 / 223 == 0 || ((bins18For 1 223).smallPrimes.isEmpty && bleInt (bins18For 1 223).restMassHi 0)) = false := by decide
theorem gsurv_223 : bleInt (bins18For 1 223).survLo18 0 = false := by decide
theorem gcoeffs_223 : (binElemCoeffs18 (bins18For 1 223) (1962 / 223)).tail = gpref_223_1 := by decide +kernel
theorem gfin_223 : (gr_223_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 223).survLo18, gr_223_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 223).survLo18) = g_223 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
