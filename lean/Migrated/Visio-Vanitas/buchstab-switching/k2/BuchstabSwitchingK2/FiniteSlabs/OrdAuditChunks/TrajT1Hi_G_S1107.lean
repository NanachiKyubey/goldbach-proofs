import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D98

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_79_4 : addGapBin18.loopR g_78 79 (1 + gpref_79_3.length) gseg_79_4 gr_79_3 = gr_79_4 := by decide +kernel
theorem gnonempty_79 : g_78.1.isEmpty = false := by decide
theorem gactive_79 : (1962 / 79 == 0 || ((bins18For 1 79).smallPrimes.isEmpty && bleInt (bins18For 1 79).restMassHi 0)) = false := by decide
theorem gsurv_79 : bleInt (bins18For 1 79).survLo18 0 = false := by decide
theorem gcoeffs_79 : (binElemCoeffs18 (bins18For 1 79) (1962 / 79)).tail = gpref_79_4 := by decide +kernel
theorem gfin_79 : (gr_79_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 79).survLo18, gr_79_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 79).survLo18) = g_79 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
