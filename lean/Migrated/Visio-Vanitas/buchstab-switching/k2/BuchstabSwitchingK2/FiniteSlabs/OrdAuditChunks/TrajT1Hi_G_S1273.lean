import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D116

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_123_2 : addGapBin18.loopR g_122 123 (1 + gpref_123_1.length) gseg_123_2 gr_123_1 = gr_123_2 := by decide +kernel
theorem gnonempty_123 : g_122.1.isEmpty = false := by decide
theorem gactive_123 : (1962 / 123 == 0 || ((bins18For 1 123).smallPrimes.isEmpty && bleInt (bins18For 1 123).restMassHi 0)) = false := by decide
theorem gsurv_123 : bleInt (bins18For 1 123).survLo18 0 = false := by decide
theorem gcoeffs_123 : (binElemCoeffs18 (bins18For 1 123) (1962 / 123)).tail = gpref_123_2 := by decide +kernel
theorem gfin_123 : (gr_123_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 123).survLo18, gr_123_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 123).survLo18) = g_123 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
