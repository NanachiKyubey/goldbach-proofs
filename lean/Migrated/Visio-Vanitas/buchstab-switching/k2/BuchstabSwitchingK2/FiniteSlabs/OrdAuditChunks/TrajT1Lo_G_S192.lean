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

theorem grstep_46_1 : addGapBin18.loopR g_45 46 (1 + gpref_46_0.length) gseg_46_1 gr_46_0 = gr_46_1 := by decide +kernel
theorem gnonempty_46 : g_45.1.isEmpty = false := by decide
theorem gactive_46 : (919 / 46 == 0 || ((bins18For 1 46).smallPrimes.isEmpty && bleInt (bins18For 1 46).restMassHi 0)) = false := by decide
theorem gsurv_46 : bleInt (bins18For 1 46).survLo18 0 = false := by decide
theorem gcoeffs_46 : (binElemCoeffs18 (bins18For 1 46) (919 / 46)).tail = gpref_46_1 := by decide +kernel
theorem gfin_46 : (gr_46_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 46).survLo18, gr_46_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 46).survLo18) = g_46 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
