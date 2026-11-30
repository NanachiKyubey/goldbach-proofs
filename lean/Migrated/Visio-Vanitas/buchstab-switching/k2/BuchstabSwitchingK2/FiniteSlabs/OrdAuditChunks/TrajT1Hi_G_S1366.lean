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

theorem grstep_157_1 : addGapBin18.loopR g_156 157 (1 + gpref_157_0.length) gseg_157_1 gr_157_0 = gr_157_1 := by decide +kernel
theorem gnonempty_157 : g_156.1.isEmpty = false := by decide
theorem gactive_157 : (1962 / 157 == 0 || ((bins18For 1 157).smallPrimes.isEmpty && bleInt (bins18For 1 157).restMassHi 0)) = false := by decide
theorem gsurv_157 : bleInt (bins18For 1 157).survLo18 0 = false := by decide
theorem gcoeffs_157 : (binElemCoeffs18 (bins18For 1 157) (1962 / 157)).tail = gpref_157_1 := by decide +kernel
theorem gfin_157 : (gr_157_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 157).survLo18, gr_157_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 157).survLo18) = g_157 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
