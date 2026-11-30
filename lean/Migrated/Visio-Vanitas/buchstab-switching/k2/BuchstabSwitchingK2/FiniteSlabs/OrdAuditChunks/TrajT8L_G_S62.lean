import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem grstep_71_1 : addGapBin18.loopR g_70 71 (1 + gpref_71_0.length) gseg_71_1 gr_71_0 = gr_71_1 := by decide +kernel
theorem gnonempty_71 : g_70.1.isEmpty = false := by decide
theorem gactive_71 : (982 / 71 == 0 || ((bins18For 8 71).smallPrimes.isEmpty && bleInt (bins18For 8 71).restMassHi 0)) = false := by decide
theorem gsurv_71 : bleInt (bins18For 8 71).survLo18 0 = false := by decide
theorem gcoeffs_71 : (binElemCoeffs18 (bins18For 8 71) (982 / 71)).tail = gpref_71_1 := by decide +kernel
theorem gfin_71 : (gr_71_1.1.map fun v => ceilDiv (v * S28) (bins18For 8 71).survLo18, gr_71_1.2.map fun v => ceilDiv (v * S28) (bins18For 8 71).survLo18) = g_71 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
