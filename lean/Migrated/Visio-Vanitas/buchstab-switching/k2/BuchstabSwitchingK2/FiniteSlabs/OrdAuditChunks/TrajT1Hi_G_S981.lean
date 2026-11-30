import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D85
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D86

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_58_6 : addGapBin18.loopR g_57 58 (1 + gpref_58_5.length) gseg_58_6 gr_58_5 = gr_58_6 := by decide +kernel
theorem gnonempty_58 : g_57.1.isEmpty = false := by decide
theorem gactive_58 : (1962 / 58 == 0 || ((bins18For 1 58).smallPrimes.isEmpty && bleInt (bins18For 1 58).restMassHi 0)) = false := by decide
theorem gsurv_58 : bleInt (bins18For 1 58).survLo18 0 = false := by decide
theorem gcoeffs_58 : (binElemCoeffs18 (bins18For 1 58) (1962 / 58)).tail = gpref_58_6 := by decide +kernel
theorem gfin_58 : (gr_58_6.1.map fun v => ceilDiv (v * S28) (bins18For 1 58).survLo18, gr_58_6.2.map fun v => ceilDiv (v * S28) (bins18For 1 58).survLo18) = g_58 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
