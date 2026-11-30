import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D124
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D125

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_150_1 : addGapBin18.loopR g_149 150 (1 + gpref_150_0.length) gseg_150_1 gr_150_0 = gr_150_1 := by decide +kernel
theorem gnonempty_150 : g_149.1.isEmpty = false := by decide
theorem gactive_150 : (1962 / 150 == 0 || ((bins18For 1 150).smallPrimes.isEmpty && bleInt (bins18For 1 150).restMassHi 0)) = false := by decide
theorem gsurv_150 : bleInt (bins18For 1 150).survLo18 0 = false := by decide
theorem gcoeffs_150 : (binElemCoeffs18 (bins18For 1 150) (1962 / 150)).tail = gpref_150_1 := by decide +kernel
theorem gfin_150 : (gr_150_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 150).survLo18, gr_150_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 150).survLo18) = g_150 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
