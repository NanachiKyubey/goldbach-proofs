import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D105

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_94_3 : addGapBin18.loopR g_93 94 (1 + gpref_94_2.length) gseg_94_3 gr_94_2 = gr_94_3 := by decide +kernel
theorem gnonempty_94 : g_93.1.isEmpty = false := by decide
theorem gactive_94 : (1962 / 94 == 0 || ((bins18For 1 94).smallPrimes.isEmpty && bleInt (bins18For 1 94).restMassHi 0)) = false := by decide
theorem gsurv_94 : bleInt (bins18For 1 94).survLo18 0 = false := by decide
theorem gcoeffs_94 : (binElemCoeffs18 (bins18For 1 94) (1962 / 94)).tail = gpref_94_3 := by decide +kernel
theorem gfin_94 : (gr_94_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 94).survLo18, gr_94_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 94).survLo18) = g_94 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
