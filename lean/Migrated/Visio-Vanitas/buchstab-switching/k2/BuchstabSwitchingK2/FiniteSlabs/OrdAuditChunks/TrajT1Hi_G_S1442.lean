import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D136

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_195_1 : addGapBin18.loopR g_194 195 (1 + gpref_195_0.length) gseg_195_1 gr_195_0 = gr_195_1 := by decide +kernel
theorem gnonempty_195 : g_194.1.isEmpty = false := by decide
theorem gactive_195 : (1962 / 195 == 0 || ((bins18For 1 195).smallPrimes.isEmpty && bleInt (bins18For 1 195).restMassHi 0)) = false := by decide
theorem gsurv_195 : bleInt (bins18For 1 195).survLo18 0 = false := by decide
theorem gcoeffs_195 : (binElemCoeffs18 (bins18For 1 195) (1962 / 195)).tail = gpref_195_1 := by decide +kernel
theorem gfin_195 : (gr_195_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 195).survLo18, gr_195_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 195).survLo18) = g_195 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
