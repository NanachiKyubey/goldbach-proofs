import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D139

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_207_1 : addGapBin18.loopR g_206 207 (1 + gpref_207_0.length) gseg_207_1 gr_207_0 = gr_207_1 := by decide +kernel
theorem gnonempty_207 : g_206.1.isEmpty = false := by decide
theorem gactive_207 : (1962 / 207 == 0 || ((bins18For 1 207).smallPrimes.isEmpty && bleInt (bins18For 1 207).restMassHi 0)) = false := by decide
theorem gsurv_207 : bleInt (bins18For 1 207).survLo18 0 = false := by decide
theorem gcoeffs_207 : (binElemCoeffs18 (bins18For 1 207) (1962 / 207)).tail = gpref_207_1 := by decide +kernel
theorem gfin_207 : (gr_207_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 207).survLo18, gr_207_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 207).survLo18) = g_207 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
