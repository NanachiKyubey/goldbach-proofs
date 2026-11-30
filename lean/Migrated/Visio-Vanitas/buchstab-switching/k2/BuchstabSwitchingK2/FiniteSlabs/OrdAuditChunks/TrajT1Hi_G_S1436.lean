import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D135

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_192_1 : addGapBin18.loopR g_191 192 (1 + gpref_192_0.length) gseg_192_1 gr_192_0 = gr_192_1 := by decide +kernel
theorem gnonempty_192 : g_191.1.isEmpty = false := by decide
theorem gactive_192 : (1962 / 192 == 0 || ((bins18For 1 192).smallPrimes.isEmpty && bleInt (bins18For 1 192).restMassHi 0)) = false := by decide
theorem gsurv_192 : bleInt (bins18For 1 192).survLo18 0 = false := by decide
theorem gcoeffs_192 : (binElemCoeffs18 (bins18For 1 192) (1962 / 192)).tail = gpref_192_1 := by decide +kernel
theorem gfin_192 : (gr_192_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 192).survLo18, gr_192_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 192).survLo18) = g_192 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
