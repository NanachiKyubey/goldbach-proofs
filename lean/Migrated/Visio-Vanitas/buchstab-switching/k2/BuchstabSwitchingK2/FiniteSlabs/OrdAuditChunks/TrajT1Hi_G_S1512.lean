import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D144
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D145

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_230_1 : addGapBin18.loopR g_229 230 (1 + gpref_230_0.length) gseg_230_1 gr_230_0 = gr_230_1 := by decide +kernel
theorem gnonempty_230 : g_229.1.isEmpty = false := by decide
theorem gactive_230 : (1962 / 230 == 0 || ((bins18For 1 230).smallPrimes.isEmpty && bleInt (bins18For 1 230).restMassHi 0)) = false := by decide
theorem gsurv_230 : bleInt (bins18For 1 230).survLo18 0 = false := by decide
theorem gcoeffs_230 : (binElemCoeffs18 (bins18For 1 230) (1962 / 230)).tail = gpref_230_1 := by decide +kernel
theorem gfin_230 : (gr_230_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 230).survLo18, gr_230_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 230).survLo18) = g_230 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
