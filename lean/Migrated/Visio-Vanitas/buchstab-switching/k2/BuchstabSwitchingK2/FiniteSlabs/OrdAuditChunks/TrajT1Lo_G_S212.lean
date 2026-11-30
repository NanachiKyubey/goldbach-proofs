import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_56_1 : addGapBin18.loopR g_55 56 (1 + gpref_56_0.length) gseg_56_1 gr_56_0 = gr_56_1 := by decide +kernel
theorem gnonempty_56 : g_55.1.isEmpty = false := by decide
theorem gactive_56 : (919 / 56 == 0 || ((bins18For 1 56).smallPrimes.isEmpty && bleInt (bins18For 1 56).restMassHi 0)) = false := by decide
theorem gsurv_56 : bleInt (bins18For 1 56).survLo18 0 = false := by decide
theorem gcoeffs_56 : (binElemCoeffs18 (bins18For 1 56) (919 / 56)).tail = gpref_56_1 := by decide +kernel
theorem gfin_56 : (gr_56_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 56).survLo18, gr_56_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 56).survLo18) = g_56 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
