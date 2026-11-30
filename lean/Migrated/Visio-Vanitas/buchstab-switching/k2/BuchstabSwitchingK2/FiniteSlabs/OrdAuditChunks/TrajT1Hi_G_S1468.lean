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

theorem grstep_208_1 : addGapBin18.loopR g_207 208 (1 + gpref_208_0.length) gseg_208_1 gr_208_0 = gr_208_1 := by decide +kernel
theorem gnonempty_208 : g_207.1.isEmpty = false := by decide
theorem gactive_208 : (1962 / 208 == 0 || ((bins18For 1 208).smallPrimes.isEmpty && bleInt (bins18For 1 208).restMassHi 0)) = false := by decide
theorem gsurv_208 : bleInt (bins18For 1 208).survLo18 0 = false := by decide
theorem gcoeffs_208 : (binElemCoeffs18 (bins18For 1 208) (1962 / 208)).tail = gpref_208_1 := by decide +kernel
theorem gfin_208 : (gr_208_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 208).survLo18, gr_208_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 208).survLo18) = g_208 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
