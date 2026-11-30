import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D104

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_91_3 : addGapBin18.loopR g_90 91 (1 + gpref_91_2.length) gseg_91_3 gr_91_2 = gr_91_3 := by decide +kernel
theorem gnonempty_91 : g_90.1.isEmpty = false := by decide
theorem gactive_91 : (1962 / 91 == 0 || ((bins18For 1 91).smallPrimes.isEmpty && bleInt (bins18For 1 91).restMassHi 0)) = false := by decide
theorem gsurv_91 : bleInt (bins18For 1 91).survLo18 0 = false := by decide
theorem gcoeffs_91 : (binElemCoeffs18 (bins18For 1 91) (1962 / 91)).tail = gpref_91_3 := by decide +kernel
theorem gfin_91 : (gr_91_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 91).survLo18, gr_91_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 91).survLo18) = g_91 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
