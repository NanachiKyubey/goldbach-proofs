import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D142
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D143

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_222_1 : addGapBin18.loopR g_221 222 (1 + gpref_222_0.length) gseg_222_1 gr_222_0 = gr_222_1 := by decide +kernel
theorem gnonempty_222 : g_221.1.isEmpty = false := by decide
theorem gactive_222 : (1962 / 222 == 0 || ((bins18For 1 222).smallPrimes.isEmpty && bleInt (bins18For 1 222).restMassHi 0)) = false := by decide
theorem gsurv_222 : bleInt (bins18For 1 222).survLo18 0 = false := by decide
theorem gcoeffs_222 : (binElemCoeffs18 (bins18For 1 222) (1962 / 222)).tail = gpref_222_1 := by decide +kernel
theorem gfin_222 : (gr_222_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 222).survLo18, gr_222_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 222).survLo18) = g_222 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
