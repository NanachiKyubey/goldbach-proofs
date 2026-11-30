import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D103
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D104

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_90_3 : addGapBin18.loopR g_89 90 (1 + gpref_90_2.length) gseg_90_3 gr_90_2 = gr_90_3 := by decide +kernel
theorem gnonempty_90 : g_89.1.isEmpty = false := by decide
theorem gactive_90 : (1962 / 90 == 0 || ((bins18For 1 90).smallPrimes.isEmpty && bleInt (bins18For 1 90).restMassHi 0)) = false := by decide
theorem gsurv_90 : bleInt (bins18For 1 90).survLo18 0 = false := by decide
theorem gcoeffs_90 : (binElemCoeffs18 (bins18For 1 90) (1962 / 90)).tail = gpref_90_3 := by decide +kernel
theorem gfin_90 : (gr_90_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 90).survLo18, gr_90_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 90).survLo18) = g_90 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
