import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_30_1 : addGapBin18.loopR g_29 30 (1 + gpref_30_0.length) gseg_30_1 gr_30_0 = gr_30_1 := by decide +kernel
theorem gnonempty_30 : g_29.1.isEmpty = false := by decide
theorem gactive_30 : (745 / 30 == 0 || ((bins18For 4 30).smallPrimes.isEmpty && bleInt (bins18For 4 30).restMassHi 0)) = false := by decide
theorem gsurv_30 : bleInt (bins18For 4 30).survLo18 0 = false := by decide
theorem gcoeffs_30 : (binElemCoeffs18 (bins18For 4 30) (745 / 30)).tail = gpref_30_1 := by decide +kernel
theorem gfin_30 : (gr_30_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 30).survLo18, gr_30_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 30).survLo18) = g_30 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
