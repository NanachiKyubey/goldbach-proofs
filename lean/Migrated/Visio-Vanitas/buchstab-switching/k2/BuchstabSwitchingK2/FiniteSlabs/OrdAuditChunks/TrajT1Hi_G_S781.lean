import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D67
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D68

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_36_11 : addGapBin18.loopR g_35 36 (1 + gpref_36_10.length) gseg_36_11 gr_36_10 = gr_36_11 := by decide +kernel
theorem gnonempty_36 : g_35.1.isEmpty = false := by decide
theorem gactive_36 : (1962 / 36 == 0 || ((bins18For 1 36).smallPrimes.isEmpty && bleInt (bins18For 1 36).restMassHi 0)) = false := by decide
theorem gsurv_36 : bleInt (bins18For 1 36).survLo18 0 = false := by decide
theorem gcoeffs_36 : (binElemCoeffs18 (bins18For 1 36) (1962 / 36)).tail = gpref_36_11 := by decide +kernel
theorem gfin_36 : (gr_36_11.1.map fun v => ceilDiv (v * S28) (bins18For 1 36).survLo18, gr_36_11.2.map fun v => ceilDiv (v * S28) (bins18For 1 36).survLo18) = g_36 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
