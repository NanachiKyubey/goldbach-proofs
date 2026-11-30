import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D107

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_98_3 : addGapBin18.loopR g_97 98 (1 + gpref_98_2.length) gseg_98_3 gr_98_2 = gr_98_3 := by decide +kernel
theorem gnonempty_98 : g_97.1.isEmpty = false := by decide
theorem gactive_98 : (1962 / 98 == 0 || ((bins18For 1 98).smallPrimes.isEmpty && bleInt (bins18For 1 98).restMassHi 0)) = false := by decide
theorem gsurv_98 : bleInt (bins18For 1 98).survLo18 0 = false := by decide
theorem gcoeffs_98 : (binElemCoeffs18 (bins18For 1 98) (1962 / 98)).tail = gpref_98_3 := by decide +kernel
theorem gfin_98 : (gr_98_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 98).survLo18, gr_98_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 98).survLo18) = g_98 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
