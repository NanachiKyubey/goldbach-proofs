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

theorem grstep_212_1 : addGapBin18.loopR g_211 212 (1 + gpref_212_0.length) gseg_212_1 gr_212_0 = gr_212_1 := by decide +kernel
theorem gnonempty_212 : g_211.1.isEmpty = false := by decide
theorem gactive_212 : (1962 / 212 == 0 || ((bins18For 1 212).smallPrimes.isEmpty && bleInt (bins18For 1 212).restMassHi 0)) = false := by decide
theorem gsurv_212 : bleInt (bins18For 1 212).survLo18 0 = false := by decide
theorem gcoeffs_212 : (binElemCoeffs18 (bins18For 1 212) (1962 / 212)).tail = gpref_212_1 := by decide +kernel
theorem gfin_212 : (gr_212_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 212).survLo18, gr_212_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 212).survLo18) = g_212 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
