import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D129

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_169_1 : addGapBin18.loopR g_168 169 (1 + gpref_169_0.length) gseg_169_1 gr_169_0 = gr_169_1 := by decide +kernel
theorem gnonempty_169 : g_168.1.isEmpty = false := by decide
theorem gactive_169 : (1962 / 169 == 0 || ((bins18For 1 169).smallPrimes.isEmpty && bleInt (bins18For 1 169).restMassHi 0)) = false := by decide
theorem gsurv_169 : bleInt (bins18For 1 169).survLo18 0 = false := by decide
theorem gcoeffs_169 : (binElemCoeffs18 (bins18For 1 169) (1962 / 169)).tail = gpref_169_1 := by decide +kernel
theorem gfin_169 : (gr_169_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 169).survLo18, gr_169_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 169).survLo18) = g_169 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
