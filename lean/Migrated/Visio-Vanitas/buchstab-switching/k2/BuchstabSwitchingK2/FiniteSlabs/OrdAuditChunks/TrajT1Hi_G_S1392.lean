import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D129
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D130

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_170_1 : addGapBin18.loopR g_169 170 (1 + gpref_170_0.length) gseg_170_1 gr_170_0 = gr_170_1 := by decide +kernel
theorem gnonempty_170 : g_169.1.isEmpty = false := by decide
theorem gactive_170 : (1962 / 170 == 0 || ((bins18For 1 170).smallPrimes.isEmpty && bleInt (bins18For 1 170).restMassHi 0)) = false := by decide
theorem gsurv_170 : bleInt (bins18For 1 170).survLo18 0 = false := by decide
theorem gcoeffs_170 : (binElemCoeffs18 (bins18For 1 170) (1962 / 170)).tail = gpref_170_1 := by decide +kernel
theorem gfin_170 : (gr_170_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 170).survLo18, gr_170_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 170).survLo18) = g_170 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
