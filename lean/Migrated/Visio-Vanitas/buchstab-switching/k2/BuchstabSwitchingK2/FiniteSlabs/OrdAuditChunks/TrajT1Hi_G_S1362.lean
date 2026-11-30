import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D126

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_155_1 : addGapBin18.loopR g_154 155 (1 + gpref_155_0.length) gseg_155_1 gr_155_0 = gr_155_1 := by decide +kernel
theorem gnonempty_155 : g_154.1.isEmpty = false := by decide
theorem gactive_155 : (1962 / 155 == 0 || ((bins18For 1 155).smallPrimes.isEmpty && bleInt (bins18For 1 155).restMassHi 0)) = false := by decide
theorem gsurv_155 : bleInt (bins18For 1 155).survLo18 0 = false := by decide
theorem gcoeffs_155 : (binElemCoeffs18 (bins18For 1 155) (1962 / 155)).tail = gpref_155_1 := by decide +kernel
theorem gfin_155 : (gr_155_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 155).survLo18, gr_155_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 155).survLo18) = g_155 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
