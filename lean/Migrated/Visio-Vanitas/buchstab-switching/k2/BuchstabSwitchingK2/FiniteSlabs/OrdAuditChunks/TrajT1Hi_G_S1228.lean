import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D111

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_108_2 : addGapBin18.loopR g_107 108 (1 + gpref_108_1.length) gseg_108_2 gr_108_1 = gr_108_2 := by decide +kernel
theorem gnonempty_108 : g_107.1.isEmpty = false := by decide
theorem gactive_108 : (1962 / 108 == 0 || ((bins18For 1 108).smallPrimes.isEmpty && bleInt (bins18For 1 108).restMassHi 0)) = false := by decide
theorem gsurv_108 : bleInt (bins18For 1 108).survLo18 0 = false := by decide
theorem gcoeffs_108 : (binElemCoeffs18 (bins18For 1 108) (1962 / 108)).tail = gpref_108_2 := by decide +kernel
theorem gfin_108 : (gr_108_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 108).survLo18, gr_108_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 108).survLo18) = g_108 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
