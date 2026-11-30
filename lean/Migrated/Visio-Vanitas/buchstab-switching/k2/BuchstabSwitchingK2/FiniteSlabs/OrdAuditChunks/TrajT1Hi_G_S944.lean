import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D82
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D83

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_53_7 : addGapBin18.loopR g_52 53 (1 + gpref_53_6.length) gseg_53_7 gr_53_6 = gr_53_7 := by decide +kernel
theorem gnonempty_53 : g_52.1.isEmpty = false := by decide
theorem gactive_53 : (1962 / 53 == 0 || ((bins18For 1 53).smallPrimes.isEmpty && bleInt (bins18For 1 53).restMassHi 0)) = false := by decide
theorem gsurv_53 : bleInt (bins18For 1 53).survLo18 0 = false := by decide
theorem gcoeffs_53 : (binElemCoeffs18 (bins18For 1 53) (1962 / 53)).tail = gpref_53_7 := by decide +kernel
theorem gfin_53 : (gr_53_7.1.map fun v => ceilDiv (v * S28) (bins18For 1 53).survLo18, gr_53_7.2.map fun v => ceilDiv (v * S28) (bins18For 1 53).survLo18) = g_53 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
