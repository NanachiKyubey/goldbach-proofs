import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D120
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D121

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_137_2 : addGapBin18.loopR g_136 137 (1 + gpref_137_1.length) gseg_137_2 gr_137_1 = gr_137_2 := by decide +kernel
theorem gnonempty_137 : g_136.1.isEmpty = false := by decide
theorem gactive_137 : (1962 / 137 == 0 || ((bins18For 1 137).smallPrimes.isEmpty && bleInt (bins18For 1 137).restMassHi 0)) = false := by decide
theorem gsurv_137 : bleInt (bins18For 1 137).survLo18 0 = false := by decide
theorem gcoeffs_137 : (binElemCoeffs18 (bins18For 1 137) (1962 / 137)).tail = gpref_137_2 := by decide +kernel
theorem gfin_137 : (gr_137_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 137).survLo18, gr_137_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 137).survLo18) = g_137 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
