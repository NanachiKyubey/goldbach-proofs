import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D141
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D142

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_218_1 : addGapBin18.loopR g_217 218 (1 + gpref_218_0.length) gseg_218_1 gr_218_0 = gr_218_1 := by decide +kernel
theorem gnonempty_218 : g_217.1.isEmpty = false := by decide
theorem gactive_218 : (1962 / 218 == 0 || ((bins18For 1 218).smallPrimes.isEmpty && bleInt (bins18For 1 218).restMassHi 0)) = false := by decide
theorem gsurv_218 : bleInt (bins18For 1 218).survLo18 0 = false := by decide
theorem gcoeffs_218 : (binElemCoeffs18 (bins18For 1 218) (1962 / 218)).tail = gpref_218_1 := by decide +kernel
theorem gfin_218 : (gr_218_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 218).survLo18, gr_218_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 218).survLo18) = g_218 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
