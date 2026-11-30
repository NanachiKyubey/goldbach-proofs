import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D112

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_112_2 : addGapBin18.loopR g_111 112 (1 + gpref_112_1.length) gseg_112_2 gr_112_1 = gr_112_2 := by decide +kernel
theorem gnonempty_112 : g_111.1.isEmpty = false := by decide
theorem gactive_112 : (1962 / 112 == 0 || ((bins18For 1 112).smallPrimes.isEmpty && bleInt (bins18For 1 112).restMassHi 0)) = false := by decide
theorem gsurv_112 : bleInt (bins18For 1 112).survLo18 0 = false := by decide
theorem gcoeffs_112 : (binElemCoeffs18 (bins18For 1 112) (1962 / 112)).tail = gpref_112_2 := by decide +kernel
theorem gfin_112 : (gr_112_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 112).survLo18, gr_112_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 112).survLo18) = g_112 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
