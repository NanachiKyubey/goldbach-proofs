import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D142

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_219_1 : addGapBin18.loopR g_218 219 (1 + gpref_219_0.length) gseg_219_1 gr_219_0 = gr_219_1 := by decide +kernel
theorem gnonempty_219 : g_218.1.isEmpty = false := by decide
theorem gactive_219 : (1962 / 219 == 0 || ((bins18For 1 219).smallPrimes.isEmpty && bleInt (bins18For 1 219).restMassHi 0)) = false := by decide
theorem gsurv_219 : bleInt (bins18For 1 219).survLo18 0 = false := by decide
theorem gcoeffs_219 : (binElemCoeffs18 (bins18For 1 219) (1962 / 219)).tail = gpref_219_1 := by decide +kernel
theorem gfin_219 : (gr_219_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 219).survLo18, gr_219_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 219).survLo18) = g_219 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
