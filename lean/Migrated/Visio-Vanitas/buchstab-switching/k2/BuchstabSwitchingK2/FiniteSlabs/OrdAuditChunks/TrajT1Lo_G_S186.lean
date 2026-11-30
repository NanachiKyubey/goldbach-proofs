import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_43_1 : addGapBin18.loopR g_42 43 (1 + gpref_43_0.length) gseg_43_1 gr_43_0 = gr_43_1 := by decide +kernel
theorem gnonempty_43 : g_42.1.isEmpty = false := by decide
theorem gactive_43 : (919 / 43 == 0 || ((bins18For 1 43).smallPrimes.isEmpty && bleInt (bins18For 1 43).restMassHi 0)) = false := by decide
theorem gsurv_43 : bleInt (bins18For 1 43).survLo18 0 = false := by decide
theorem gcoeffs_43 : (binElemCoeffs18 (bins18For 1 43) (919 / 43)).tail = gpref_43_1 := by decide +kernel
theorem gfin_43 : (gr_43_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 43).survLo18, gr_43_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 43).survLo18) = g_43 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
