import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D141

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_217_1 : addGapBin18.loopR g_216 217 (1 + gpref_217_0.length) gseg_217_1 gr_217_0 = gr_217_1 := by decide +kernel
theorem gnonempty_217 : g_216.1.isEmpty = false := by decide
theorem gactive_217 : (1962 / 217 == 0 || ((bins18For 1 217).smallPrimes.isEmpty && bleInt (bins18For 1 217).restMassHi 0)) = false := by decide
theorem gsurv_217 : bleInt (bins18For 1 217).survLo18 0 = false := by decide
theorem gcoeffs_217 : (binElemCoeffs18 (bins18For 1 217) (1962 / 217)).tail = gpref_217_1 := by decide +kernel
theorem gfin_217 : (gr_217_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 217).survLo18, gr_217_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 217).survLo18) = g_217 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
