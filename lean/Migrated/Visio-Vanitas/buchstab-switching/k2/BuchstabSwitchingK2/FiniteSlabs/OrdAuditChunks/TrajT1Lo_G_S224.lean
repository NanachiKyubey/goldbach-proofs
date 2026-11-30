import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_62_1 : addGapBin18.loopR g_61 62 (1 + gpref_62_0.length) gseg_62_1 gr_62_0 = gr_62_1 := by decide +kernel
theorem gnonempty_62 : g_61.1.isEmpty = false := by decide
theorem gactive_62 : (919 / 62 == 0 || ((bins18For 1 62).smallPrimes.isEmpty && bleInt (bins18For 1 62).restMassHi 0)) = false := by decide
theorem gsurv_62 : bleInt (bins18For 1 62).survLo18 0 = false := by decide
theorem gcoeffs_62 : (binElemCoeffs18 (bins18For 1 62) (919 / 62)).tail = gpref_62_1 := by decide +kernel
theorem gfin_62 : (gr_62_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 62).survLo18, gr_62_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 62).survLo18) = g_62 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
