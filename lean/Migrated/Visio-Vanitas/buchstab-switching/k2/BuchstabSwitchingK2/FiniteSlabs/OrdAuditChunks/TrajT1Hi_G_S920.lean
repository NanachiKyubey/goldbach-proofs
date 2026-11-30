import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D80

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_50_8 : addGapBin18.loopR g_49 50 (1 + gpref_50_7.length) gseg_50_8 gr_50_7 = gr_50_8 := by decide +kernel
theorem gnonempty_50 : g_49.1.isEmpty = false := by decide
theorem gactive_50 : (1962 / 50 == 0 || ((bins18For 1 50).smallPrimes.isEmpty && bleInt (bins18For 1 50).restMassHi 0)) = false := by decide
theorem gsurv_50 : bleInt (bins18For 1 50).survLo18 0 = false := by decide
theorem gcoeffs_50 : (binElemCoeffs18 (bins18For 1 50) (1962 / 50)).tail = gpref_50_8 := by decide +kernel
theorem gfin_50 : (gr_50_8.1.map fun v => ceilDiv (v * S28) (bins18For 1 50).survLo18, gr_50_8.2.map fun v => ceilDiv (v * S28) (bins18For 1 50).survLo18) = g_50 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
