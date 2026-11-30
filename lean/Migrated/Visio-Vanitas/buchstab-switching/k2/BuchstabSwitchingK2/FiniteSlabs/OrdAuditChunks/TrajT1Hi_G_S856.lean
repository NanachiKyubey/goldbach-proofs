import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D74

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_43_9 : addGapBin18.loopR g_42 43 (1 + gpref_43_8.length) gseg_43_9 gr_43_8 = gr_43_9 := by decide +kernel
theorem gnonempty_43 : g_42.1.isEmpty = false := by decide
theorem gactive_43 : (1962 / 43 == 0 || ((bins18For 1 43).smallPrimes.isEmpty && bleInt (bins18For 1 43).restMassHi 0)) = false := by decide
theorem gsurv_43 : bleInt (bins18For 1 43).survLo18 0 = false := by decide
theorem gcoeffs_43 : (binElemCoeffs18 (bins18For 1 43) (1962 / 43)).tail = gpref_43_9 := by decide +kernel
theorem gfin_43 : (gr_43_9.1.map fun v => ceilDiv (v * S28) (bins18For 1 43).survLo18, gr_43_9.2.map fun v => ceilDiv (v * S28) (bins18For 1 43).survLo18) = g_43 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
