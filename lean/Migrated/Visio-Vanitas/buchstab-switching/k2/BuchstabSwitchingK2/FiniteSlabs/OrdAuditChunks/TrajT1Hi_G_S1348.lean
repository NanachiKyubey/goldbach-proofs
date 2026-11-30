import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D124

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_148_2 : addGapBin18.loopR g_147 148 (1 + gpref_148_1.length) gseg_148_2 gr_148_1 = gr_148_2 := by decide +kernel
theorem gnonempty_148 : g_147.1.isEmpty = false := by decide
theorem gactive_148 : (1962 / 148 == 0 || ((bins18For 1 148).smallPrimes.isEmpty && bleInt (bins18For 1 148).restMassHi 0)) = false := by decide
theorem gsurv_148 : bleInt (bins18For 1 148).survLo18 0 = false := by decide
theorem gcoeffs_148 : (binElemCoeffs18 (bins18For 1 148) (1962 / 148)).tail = gpref_148_2 := by decide +kernel
theorem gfin_148 : (gr_148_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 148).survLo18, gr_148_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 148).survLo18) = g_148 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
