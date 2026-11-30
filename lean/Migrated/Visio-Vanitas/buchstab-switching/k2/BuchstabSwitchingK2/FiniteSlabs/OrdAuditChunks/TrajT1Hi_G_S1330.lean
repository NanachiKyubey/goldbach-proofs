import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D122

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_142_2 : addGapBin18.loopR g_141 142 (1 + gpref_142_1.length) gseg_142_2 gr_142_1 = gr_142_2 := by decide +kernel
theorem gnonempty_142 : g_141.1.isEmpty = false := by decide
theorem gactive_142 : (1962 / 142 == 0 || ((bins18For 1 142).smallPrimes.isEmpty && bleInt (bins18For 1 142).restMassHi 0)) = false := by decide
theorem gsurv_142 : bleInt (bins18For 1 142).survLo18 0 = false := by decide
theorem gcoeffs_142 : (binElemCoeffs18 (bins18For 1 142) (1962 / 142)).tail = gpref_142_2 := by decide +kernel
theorem gfin_142 : (gr_142_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 142).survLo18, gr_142_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 142).survLo18) = g_142 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
