import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D113
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D114

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_116_2 : addGapBin18.loopR g_115 116 (1 + gpref_116_1.length) gseg_116_2 gr_116_1 = gr_116_2 := by decide +kernel
theorem gnonempty_116 : g_115.1.isEmpty = false := by decide
theorem gactive_116 : (1962 / 116 == 0 || ((bins18For 1 116).smallPrimes.isEmpty && bleInt (bins18For 1 116).restMassHi 0)) = false := by decide
theorem gsurv_116 : bleInt (bins18For 1 116).survLo18 0 = false := by decide
theorem gcoeffs_116 : (binElemCoeffs18 (bins18For 1 116) (1962 / 116)).tail = gpref_116_2 := by decide +kernel
theorem gfin_116 : (gr_116_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 116).survLo18, gr_116_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 116).survLo18) = g_116 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
