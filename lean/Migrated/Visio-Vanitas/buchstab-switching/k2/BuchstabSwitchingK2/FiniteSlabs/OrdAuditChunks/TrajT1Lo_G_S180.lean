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

theorem grstep_40_1 : addGapBin18.loopR g_39 40 (1 + gpref_40_0.length) gseg_40_1 gr_40_0 = gr_40_1 := by decide +kernel
theorem gnonempty_40 : g_39.1.isEmpty = false := by decide
theorem gactive_40 : (919 / 40 == 0 || ((bins18For 1 40).smallPrimes.isEmpty && bleInt (bins18For 1 40).restMassHi 0)) = false := by decide
theorem gsurv_40 : bleInt (bins18For 1 40).survLo18 0 = false := by decide
theorem gcoeffs_40 : (binElemCoeffs18 (bins18For 1 40) (919 / 40)).tail = gpref_40_1 := by decide +kernel
theorem gfin_40 : (gr_40_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 40).survLo18, gr_40_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 40).survLo18) = g_40 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
