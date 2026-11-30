import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D115
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D116

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_122_2 : addGapBin18.loopR g_121 122 (1 + gpref_122_1.length) gseg_122_2 gr_122_1 = gr_122_2 := by decide +kernel
theorem gnonempty_122 : g_121.1.isEmpty = false := by decide
theorem gactive_122 : (1962 / 122 == 0 || ((bins18For 1 122).smallPrimes.isEmpty && bleInt (bins18For 1 122).restMassHi 0)) = false := by decide
theorem gsurv_122 : bleInt (bins18For 1 122).survLo18 0 = false := by decide
theorem gcoeffs_122 : (binElemCoeffs18 (bins18For 1 122) (1962 / 122)).tail = gpref_122_2 := by decide +kernel
theorem gfin_122 : (gr_122_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 122).survLo18, gr_122_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 122).survLo18) = g_122 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
