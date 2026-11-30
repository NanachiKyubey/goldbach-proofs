import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D105
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D106

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_95_3 : addGapBin18.loopR g_94 95 (1 + gpref_95_2.length) gseg_95_3 gr_95_2 = gr_95_3 := by decide +kernel
theorem gnonempty_95 : g_94.1.isEmpty = false := by decide
theorem gactive_95 : (1962 / 95 == 0 || ((bins18For 1 95).smallPrimes.isEmpty && bleInt (bins18For 1 95).restMassHi 0)) = false := by decide
theorem gsurv_95 : bleInt (bins18For 1 95).survLo18 0 = false := by decide
theorem gcoeffs_95 : (binElemCoeffs18 (bins18For 1 95) (1962 / 95)).tail = gpref_95_3 := by decide +kernel
theorem gfin_95 : (gr_95_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 95).survLo18, gr_95_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 95).survLo18) = g_95 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
