import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem grstep_53_1 : addGapBin18.loopR g_52 53 (1 + gpref_53_0.length) gseg_53_1 gr_53_0 = gr_53_1 := by decide +kernel
theorem gnonempty_53 : g_52.1.isEmpty = false := by decide
theorem gactive_53 : (982 / 53 == 0 || ((bins18For 8 53).smallPrimes.isEmpty && bleInt (bins18For 8 53).restMassHi 0)) = false := by decide
theorem gsurv_53 : bleInt (bins18For 8 53).survLo18 0 = false := by decide
theorem gcoeffs_53 : (binElemCoeffs18 (bins18For 8 53) (982 / 53)).tail = gpref_53_1 := by decide +kernel
theorem gfin_53 : (gr_53_1.1.map fun v => ceilDiv (v * S28) (bins18For 8 53).survLo18, gr_53_1.2.map fun v => ceilDiv (v * S28) (bins18For 8 53).survLo18) = g_53 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
