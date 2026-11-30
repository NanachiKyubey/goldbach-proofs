import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D140
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D141

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_214_1 : addGapBin18.loopR g_213 214 (1 + gpref_214_0.length) gseg_214_1 gr_214_0 = gr_214_1 := by decide +kernel
theorem gnonempty_214 : g_213.1.isEmpty = false := by decide
theorem gactive_214 : (1962 / 214 == 0 || ((bins18For 1 214).smallPrimes.isEmpty && bleInt (bins18For 1 214).restMassHi 0)) = false := by decide
theorem gsurv_214 : bleInt (bins18For 1 214).survLo18 0 = false := by decide
theorem gcoeffs_214 : (binElemCoeffs18 (bins18For 1 214) (1962 / 214)).tail = gpref_214_1 := by decide +kernel
theorem gfin_214 : (gr_214_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 214).survLo18, gr_214_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 214).survLo18) = g_214 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
