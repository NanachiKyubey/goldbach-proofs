import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_29_1 : addGapBin18.loopR g_28 29 (1 + gpref_29_0.length) gseg_29_1 gr_29_0 = gr_29_1 := by decide +kernel
theorem gnonempty_29 : g_28.1.isEmpty = false := by decide
theorem gactive_29 : (745 / 29 == 0 || ((bins18For 4 29).smallPrimes.isEmpty && bleInt (bins18For 4 29).restMassHi 0)) = false := by decide
theorem gsurv_29 : bleInt (bins18For 4 29).survLo18 0 = false := by decide
theorem gcoeffs_29 : (binElemCoeffs18 (bins18For 4 29) (745 / 29)).tail = gpref_29_1 := by decide +kernel
theorem gfin_29 : (gr_29_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 29).survLo18, gr_29_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 29).survLo18) = g_29 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
