import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_31_1 : addGapBin18.loopR g_30 31 (1 + gpref_31_0.length) gseg_31_1 gr_31_0 = gr_31_1 := by decide +kernel
theorem gnonempty_31 : g_30.1.isEmpty = false := by decide
theorem gactive_31 : (745 / 31 == 0 || ((bins18For 4 31).smallPrimes.isEmpty && bleInt (bins18For 4 31).restMassHi 0)) = false := by decide
theorem gsurv_31 : bleInt (bins18For 4 31).survLo18 0 = false := by decide
theorem gcoeffs_31 : (binElemCoeffs18 (bins18For 4 31) (745 / 31)).tail = gpref_31_1 := by decide +kernel
theorem gfin_31 : (gr_31_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 31).survLo18, gr_31_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 31).survLo18) = g_31 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
