import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_36_1 : addGapBin18.loopR g_35 36 (1 + gpref_36_0.length) gseg_36_1 gr_36_0 = gr_36_1 := by decide +kernel
theorem gnonempty_36 : g_35.1.isEmpty = false := by decide
theorem gactive_36 : (745 / 36 == 0 || ((bins18For 4 36).smallPrimes.isEmpty && bleInt (bins18For 4 36).restMassHi 0)) = false := by decide
theorem gsurv_36 : bleInt (bins18For 4 36).survLo18 0 = false := by decide
theorem gcoeffs_36 : (binElemCoeffs18 (bins18For 4 36) (745 / 36)).tail = gpref_36_1 := by decide +kernel
theorem gfin_36 : (gr_36_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 36).survLo18, gr_36_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 36).survLo18) = g_36 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
