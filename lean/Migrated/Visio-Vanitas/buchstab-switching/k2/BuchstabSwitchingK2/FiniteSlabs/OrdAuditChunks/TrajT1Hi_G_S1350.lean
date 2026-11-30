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

theorem grstep_149_1 : addGapBin18.loopR g_148 149 (1 + gpref_149_0.length) gseg_149_1 gr_149_0 = gr_149_1 := by decide +kernel
theorem gnonempty_149 : g_148.1.isEmpty = false := by decide
theorem gactive_149 : (1962 / 149 == 0 || ((bins18For 1 149).smallPrimes.isEmpty && bleInt (bins18For 1 149).restMassHi 0)) = false := by decide
theorem gsurv_149 : bleInt (bins18For 1 149).survLo18 0 = false := by decide
theorem gcoeffs_149 : (binElemCoeffs18 (bins18For 1 149) (1962 / 149)).tail = gpref_149_1 := by decide +kernel
theorem gfin_149 : (gr_149_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 149).survLo18, gr_149_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 149).survLo18) = g_149 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
