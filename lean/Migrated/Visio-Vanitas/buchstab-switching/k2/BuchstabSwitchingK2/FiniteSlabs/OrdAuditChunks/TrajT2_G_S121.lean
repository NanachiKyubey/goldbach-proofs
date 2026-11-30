import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_36_2 : addGapBin18.loopR g_35 36 (1 + gpref_36_1.length) gseg_36_2 gr_36_1 = gr_36_2 := by decide +kernel
theorem gnonempty_36 : g_35.1.isEmpty = false := by decide
theorem gactive_36 : (961 / 36 == 0 || ((bins18For 2 36).smallPrimes.isEmpty && bleInt (bins18For 2 36).restMassHi 0)) = false := by decide
theorem gsurv_36 : bleInt (bins18For 2 36).survLo18 0 = false := by decide
theorem gcoeffs_36 : (binElemCoeffs18 (bins18For 2 36) (961 / 36)).tail = gpref_36_2 := by decide +kernel
theorem gfin_36 : (gr_36_2.1.map fun v => ceilDiv (v * S28) (bins18For 2 36).survLo18, gr_36_2.2.map fun v => ceilDiv (v * S28) (bins18For 2 36).survLo18) = g_36 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
