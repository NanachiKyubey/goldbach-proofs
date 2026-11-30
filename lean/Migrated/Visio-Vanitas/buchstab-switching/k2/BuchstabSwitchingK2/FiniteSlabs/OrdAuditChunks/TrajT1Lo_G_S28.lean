import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_7_12 : addGapBin18.loopR g_6 7 (1 + gpref_7_11.length) gseg_7_12 gr_7_11 = gr_7_12 := by decide +kernel
theorem gnonempty_7 : g_6.1.isEmpty = false := by decide
theorem gactive_7 : (919 / 7 == 0 || ((bins18For 1 7).smallPrimes.isEmpty && bleInt (bins18For 1 7).restMassHi 0)) = false := by decide
theorem gsurv_7 : bleInt (bins18For 1 7).survLo18 0 = false := by decide
theorem gcoeffs_7 : (binElemCoeffs18 (bins18For 1 7) (919 / 7)).tail = gpref_7_12 := by decide +kernel
theorem gfin_7 : (gr_7_12.1.map fun v => ceilDiv (v * S28) (bins18For 1 7).survLo18, gr_7_12.2.map fun v => ceilDiv (v * S28) (bins18For 1 7).survLo18) = g_7 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
