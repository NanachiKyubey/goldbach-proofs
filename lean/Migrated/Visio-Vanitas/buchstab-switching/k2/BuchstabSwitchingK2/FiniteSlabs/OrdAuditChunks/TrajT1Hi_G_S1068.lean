import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D94
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D95

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_72_5 : addGapBin18.loopR g_71 72 (1 + gpref_72_4.length) gseg_72_5 gr_72_4 = gr_72_5 := by decide +kernel
theorem gnonempty_72 : g_71.1.isEmpty = false := by decide
theorem gactive_72 : (1962 / 72 == 0 || ((bins18For 1 72).smallPrimes.isEmpty && bleInt (bins18For 1 72).restMassHi 0)) = false := by decide
theorem gsurv_72 : bleInt (bins18For 1 72).survLo18 0 = false := by decide
theorem gcoeffs_72 : (binElemCoeffs18 (bins18For 1 72) (1962 / 72)).tail = gpref_72_5 := by decide +kernel
theorem gfin_72 : (gr_72_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 72).survLo18, gr_72_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 72).survLo18) = g_72 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
