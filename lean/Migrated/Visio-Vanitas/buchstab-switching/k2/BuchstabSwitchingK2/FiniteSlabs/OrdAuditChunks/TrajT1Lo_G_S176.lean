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

theorem grstep_38_1 : addGapBin18.loopR g_37 38 (1 + gpref_38_0.length) gseg_38_1 gr_38_0 = gr_38_1 := by decide +kernel
theorem gnonempty_38 : g_37.1.isEmpty = false := by decide
theorem gactive_38 : (919 / 38 == 0 || ((bins18For 1 38).smallPrimes.isEmpty && bleInt (bins18For 1 38).restMassHi 0)) = false := by decide
theorem gsurv_38 : bleInt (bins18For 1 38).survLo18 0 = false := by decide
theorem gcoeffs_38 : (binElemCoeffs18 (bins18For 1 38) (919 / 38)).tail = gpref_38_1 := by decide +kernel
theorem gfin_38 : (gr_38_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 38).survLo18, gr_38_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 38).survLo18) = g_38 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
