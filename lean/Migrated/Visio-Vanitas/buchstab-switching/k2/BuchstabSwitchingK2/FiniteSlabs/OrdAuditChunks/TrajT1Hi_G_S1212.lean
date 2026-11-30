import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D109

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_103_3 : addGapBin18.loopR g_102 103 (1 + gpref_103_2.length) gseg_103_3 gr_103_2 = gr_103_3 := by decide +kernel
theorem gnonempty_103 : g_102.1.isEmpty = false := by decide
theorem gactive_103 : (1962 / 103 == 0 || ((bins18For 1 103).smallPrimes.isEmpty && bleInt (bins18For 1 103).restMassHi 0)) = false := by decide
theorem gsurv_103 : bleInt (bins18For 1 103).survLo18 0 = false := by decide
theorem gcoeffs_103 : (binElemCoeffs18 (bins18For 1 103) (1962 / 103)).tail = gpref_103_3 := by decide +kernel
theorem gfin_103 : (gr_103_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 103).survLo18, gr_103_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 103).survLo18) = g_103 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
