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

theorem grstep_33_1 : addGapBin18.loopR g_32 33 (1 + gpref_33_0.length) gseg_33_1 gr_33_0 = gr_33_1 := by decide +kernel
theorem gnonempty_33 : g_32.1.isEmpty = false := by decide
theorem gactive_33 : (745 / 33 == 0 || ((bins18For 4 33).smallPrimes.isEmpty && bleInt (bins18For 4 33).restMassHi 0)) = false := by decide
theorem gsurv_33 : bleInt (bins18For 4 33).survLo18 0 = false := by decide
theorem gcoeffs_33 : (binElemCoeffs18 (bins18For 4 33) (745 / 33)).tail = gpref_33_1 := by decide +kernel
theorem gfin_33 : (gr_33_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 33).survLo18, gr_33_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 33).survLo18) = g_33 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
