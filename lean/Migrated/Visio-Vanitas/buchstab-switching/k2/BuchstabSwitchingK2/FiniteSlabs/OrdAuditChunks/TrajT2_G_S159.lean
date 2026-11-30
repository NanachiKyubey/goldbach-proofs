import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_53_1 : addGapBin18.loopR g_52 53 (1 + gpref_53_0.length) gseg_53_1 gr_53_0 = gr_53_1 := by decide +kernel
theorem gnonempty_53 : g_52.1.isEmpty = false := by decide
theorem gactive_53 : (961 / 53 == 0 || ((bins18For 2 53).smallPrimes.isEmpty && bleInt (bins18For 2 53).restMassHi 0)) = false := by decide
theorem gsurv_53 : bleInt (bins18For 2 53).survLo18 0 = false := by decide
theorem gcoeffs_53 : (binElemCoeffs18 (bins18For 2 53) (961 / 53)).tail = gpref_53_1 := by decide +kernel
theorem gfin_53 : (gr_53_1.1.map fun v => ceilDiv (v * S28) (bins18For 2 53).survLo18, gr_53_1.2.map fun v => ceilDiv (v * S28) (bins18For 2 53).survLo18) = g_53 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
