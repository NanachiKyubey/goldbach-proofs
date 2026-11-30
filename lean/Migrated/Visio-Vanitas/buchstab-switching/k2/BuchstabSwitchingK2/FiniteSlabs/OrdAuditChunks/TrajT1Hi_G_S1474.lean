import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D140

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_211_1 : addGapBin18.loopR g_210 211 (1 + gpref_211_0.length) gseg_211_1 gr_211_0 = gr_211_1 := by decide +kernel
theorem gnonempty_211 : g_210.1.isEmpty = false := by decide
theorem gactive_211 : (1962 / 211 == 0 || ((bins18For 1 211).smallPrimes.isEmpty && bleInt (bins18For 1 211).restMassHi 0)) = false := by decide
theorem gsurv_211 : bleInt (bins18For 1 211).survLo18 0 = false := by decide
theorem gcoeffs_211 : (binElemCoeffs18 (bins18For 1 211) (1962 / 211)).tail = gpref_211_1 := by decide +kernel
theorem gfin_211 : (gr_211_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 211).survLo18, gr_211_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 211).survLo18) = g_211 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
