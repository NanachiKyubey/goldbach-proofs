import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_28_1 : addGapBin18.loopR g_27 28 (1 + gpref_28_0.length) gseg_28_1 gr_28_0 = gr_28_1 := by decide +kernel
theorem gnonempty_28 : g_27.1.isEmpty = false := by decide
theorem gactive_28 : (745 / 28 == 0 || ((bins18For 4 28).smallPrimes.isEmpty && bleInt (bins18For 4 28).restMassHi 0)) = false := by decide
theorem gsurv_28 : bleInt (bins18For 4 28).survLo18 0 = false := by decide
theorem gcoeffs_28 : (binElemCoeffs18 (bins18For 4 28) (745 / 28)).tail = gpref_28_1 := by decide +kernel
theorem gfin_28 : (gr_28_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 28).survLo18, gr_28_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 28).survLo18) = g_28 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
