import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D121

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_138_2 : addGapBin18.loopR g_137 138 (1 + gpref_138_1.length) gseg_138_2 gr_138_1 = gr_138_2 := by decide +kernel
theorem gnonempty_138 : g_137.1.isEmpty = false := by decide
theorem gactive_138 : (1962 / 138 == 0 || ((bins18For 1 138).smallPrimes.isEmpty && bleInt (bins18For 1 138).restMassHi 0)) = false := by decide
theorem gsurv_138 : bleInt (bins18For 1 138).survLo18 0 = false := by decide
theorem gcoeffs_138 : (binElemCoeffs18 (bins18For 1 138) (1962 / 138)).tail = gpref_138_2 := by decide +kernel
theorem gfin_138 : (gr_138_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 138).survLo18, gr_138_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 138).survLo18) = g_138 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
