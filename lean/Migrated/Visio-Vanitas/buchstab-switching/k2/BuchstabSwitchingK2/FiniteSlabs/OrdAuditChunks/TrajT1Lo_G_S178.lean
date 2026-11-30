import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_39_1 : addGapBin18.loopR g_38 39 (1 + gpref_39_0.length) gseg_39_1 gr_39_0 = gr_39_1 := by decide +kernel
theorem gnonempty_39 : g_38.1.isEmpty = false := by decide
theorem gactive_39 : (919 / 39 == 0 || ((bins18For 1 39).smallPrimes.isEmpty && bleInt (bins18For 1 39).restMassHi 0)) = false := by decide
theorem gsurv_39 : bleInt (bins18For 1 39).survLo18 0 = false := by decide
theorem gcoeffs_39 : (binElemCoeffs18 (bins18For 1 39) (919 / 39)).tail = gpref_39_1 := by decide +kernel
theorem gfin_39 : (gr_39_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 39).survLo18, gr_39_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 39).survLo18) = g_39 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
