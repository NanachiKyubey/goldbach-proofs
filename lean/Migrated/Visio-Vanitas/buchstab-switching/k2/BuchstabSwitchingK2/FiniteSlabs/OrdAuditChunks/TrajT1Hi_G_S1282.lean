import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D117

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_126_2 : addGapBin18.loopR g_125 126 (1 + gpref_126_1.length) gseg_126_2 gr_126_1 = gr_126_2 := by decide +kernel
theorem gnonempty_126 : g_125.1.isEmpty = false := by decide
theorem gactive_126 : (1962 / 126 == 0 || ((bins18For 1 126).smallPrimes.isEmpty && bleInt (bins18For 1 126).restMassHi 0)) = false := by decide
theorem gsurv_126 : bleInt (bins18For 1 126).survLo18 0 = false := by decide
theorem gcoeffs_126 : (binElemCoeffs18 (bins18For 1 126) (1962 / 126)).tail = gpref_126_2 := by decide +kernel
theorem gfin_126 : (gr_126_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 126).survLo18, gr_126_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 126).survLo18) = g_126 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
