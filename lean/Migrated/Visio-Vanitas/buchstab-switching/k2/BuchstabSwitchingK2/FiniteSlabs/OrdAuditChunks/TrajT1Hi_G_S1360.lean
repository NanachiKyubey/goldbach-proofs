import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D125
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D126

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_154_1 : addGapBin18.loopR g_153 154 (1 + gpref_154_0.length) gseg_154_1 gr_154_0 = gr_154_1 := by decide +kernel
theorem gnonempty_154 : g_153.1.isEmpty = false := by decide
theorem gactive_154 : (1962 / 154 == 0 || ((bins18For 1 154).smallPrimes.isEmpty && bleInt (bins18For 1 154).restMassHi 0)) = false := by decide
theorem gsurv_154 : bleInt (bins18For 1 154).survLo18 0 = false := by decide
theorem gcoeffs_154 : (binElemCoeffs18 (bins18For 1 154) (1962 / 154)).tail = gpref_154_1 := by decide +kernel
theorem gfin_154 : (gr_154_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 154).survLo18, gr_154_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 154).survLo18) = g_154 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
