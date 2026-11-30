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

theorem grstep_61_1 : addGapBin18.loopR g_60 61 (1 + gpref_61_0.length) gseg_61_1 gr_61_0 = gr_61_1 := by decide +kernel
theorem gnonempty_61 : g_60.1.isEmpty = false := by decide
theorem gactive_61 : (919 / 61 == 0 || ((bins18For 1 61).smallPrimes.isEmpty && bleInt (bins18For 1 61).restMassHi 0)) = false := by decide
theorem gsurv_61 : bleInt (bins18For 1 61).survLo18 0 = false := by decide
theorem gcoeffs_61 : (binElemCoeffs18 (bins18For 1 61) (919 / 61)).tail = gpref_61_1 := by decide +kernel
theorem gfin_61 : (gr_61_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 61).survLo18, gr_61_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 61).survLo18) = g_61 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
