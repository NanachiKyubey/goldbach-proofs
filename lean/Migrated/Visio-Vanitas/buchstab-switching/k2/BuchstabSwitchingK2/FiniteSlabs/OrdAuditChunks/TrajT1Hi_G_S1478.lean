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

theorem grstep_213_1 : addGapBin18.loopR g_212 213 (1 + gpref_213_0.length) gseg_213_1 gr_213_0 = gr_213_1 := by decide +kernel
theorem gnonempty_213 : g_212.1.isEmpty = false := by decide
theorem gactive_213 : (1962 / 213 == 0 || ((bins18For 1 213).smallPrimes.isEmpty && bleInt (bins18For 1 213).restMassHi 0)) = false := by decide
theorem gsurv_213 : bleInt (bins18For 1 213).survLo18 0 = false := by decide
theorem gcoeffs_213 : (binElemCoeffs18 (bins18For 1 213) (1962 / 213)).tail = gpref_213_1 := by decide +kernel
theorem gfin_213 : (gr_213_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 213).survLo18, gr_213_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 213).survLo18) = g_213 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
