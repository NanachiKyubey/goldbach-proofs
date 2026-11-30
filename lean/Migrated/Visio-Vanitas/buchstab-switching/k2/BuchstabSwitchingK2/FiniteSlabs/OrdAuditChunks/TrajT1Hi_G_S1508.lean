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

theorem grstep_228_1 : addGapBin18.loopR g_227 228 (1 + gpref_228_0.length) gseg_228_1 gr_228_0 = gr_228_1 := by decide +kernel
theorem gnonempty_228 : g_227.1.isEmpty = false := by decide
theorem gactive_228 : (1962 / 228 == 0 || ((bins18For 1 228).smallPrimes.isEmpty && bleInt (bins18For 1 228).restMassHi 0)) = false := by decide
theorem gsurv_228 : bleInt (bins18For 1 228).survLo18 0 = false := by decide
theorem gcoeffs_228 : (binElemCoeffs18 (bins18For 1 228) (1962 / 228)).tail = gpref_228_1 := by decide +kernel
theorem gfin_228 : (gr_228_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 228).survLo18, gr_228_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 228).survLo18) = g_228 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
