import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D118

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_129_2 : addGapBin18.loopR g_128 129 (1 + gpref_129_1.length) gseg_129_2 gr_129_1 = gr_129_2 := by decide +kernel
theorem gnonempty_129 : g_128.1.isEmpty = false := by decide
theorem gactive_129 : (1962 / 129 == 0 || ((bins18For 1 129).smallPrimes.isEmpty && bleInt (bins18For 1 129).restMassHi 0)) = false := by decide
theorem gsurv_129 : bleInt (bins18For 1 129).survLo18 0 = false := by decide
theorem gcoeffs_129 : (binElemCoeffs18 (bins18For 1 129) (1962 / 129)).tail = gpref_129_2 := by decide +kernel
theorem gfin_129 : (gr_129_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 129).survLo18, gr_129_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 129).survLo18) = g_129 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
