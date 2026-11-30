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

theorem grstep_63_1 : addGapBin18.loopR g_62 63 (1 + gpref_63_0.length) gseg_63_1 gr_63_0 = gr_63_1 := by decide +kernel
theorem gnonempty_63 : g_62.1.isEmpty = false := by decide
theorem gactive_63 : (919 / 63 == 0 || ((bins18For 1 63).smallPrimes.isEmpty && bleInt (bins18For 1 63).restMassHi 0)) = false := by decide
theorem gsurv_63 : bleInt (bins18For 1 63).survLo18 0 = false := by decide
theorem gcoeffs_63 : (binElemCoeffs18 (bins18For 1 63) (919 / 63)).tail = gpref_63_1 := by decide +kernel
theorem gfin_63 : (gr_63_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 63).survLo18, gr_63_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 63).survLo18) = g_63 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
