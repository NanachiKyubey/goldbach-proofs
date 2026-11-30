import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D144

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_227_1 : addGapBin18.loopR g_226 227 (1 + gpref_227_0.length) gseg_227_1 gr_227_0 = gr_227_1 := by decide +kernel
theorem gnonempty_227 : g_226.1.isEmpty = false := by decide
theorem gactive_227 : (1962 / 227 == 0 || ((bins18For 1 227).smallPrimes.isEmpty && bleInt (bins18For 1 227).restMassHi 0)) = false := by decide
theorem gsurv_227 : bleInt (bins18For 1 227).survLo18 0 = false := by decide
theorem gcoeffs_227 : (binElemCoeffs18 (bins18For 1 227) (1962 / 227)).tail = gpref_227_1 := by decide +kernel
theorem gfin_227 : (gr_227_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 227).survLo18, gr_227_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 227).survLo18) = g_227 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
