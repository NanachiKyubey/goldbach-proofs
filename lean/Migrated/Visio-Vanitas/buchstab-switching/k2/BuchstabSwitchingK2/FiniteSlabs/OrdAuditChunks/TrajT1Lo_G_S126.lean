import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_22_3 : addGapBin18.loopR g_21 22 (1 + gpref_22_2.length) gseg_22_3 gr_22_2 = gr_22_3 := by decide +kernel
theorem gnonempty_22 : g_21.1.isEmpty = false := by decide
theorem gactive_22 : (919 / 22 == 0 || ((bins18For 1 22).smallPrimes.isEmpty && bleInt (bins18For 1 22).restMassHi 0)) = false := by decide
theorem gsurv_22 : bleInt (bins18For 1 22).survLo18 0 = false := by decide
theorem gcoeffs_22 : (binElemCoeffs18 (bins18For 1 22) (919 / 22)).tail = gpref_22_3 := by decide +kernel
theorem gfin_22 : (gr_22_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 22).survLo18, gr_22_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 22).survLo18) = g_22 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
