import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D143

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_224_1 : addGapBin18.loopR g_223 224 (1 + gpref_224_0.length) gseg_224_1 gr_224_0 = gr_224_1 := by decide +kernel
theorem gnonempty_224 : g_223.1.isEmpty = false := by decide
theorem gactive_224 : (1962 / 224 == 0 || ((bins18For 1 224).smallPrimes.isEmpty && bleInt (bins18For 1 224).restMassHi 0)) = false := by decide
theorem gsurv_224 : bleInt (bins18For 1 224).survLo18 0 = false := by decide
theorem gcoeffs_224 : (binElemCoeffs18 (bins18For 1 224) (1962 / 224)).tail = gpref_224_1 := by decide +kernel
theorem gfin_224 : (gr_224_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 224).survLo18, gr_224_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 224).survLo18) = g_224 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
