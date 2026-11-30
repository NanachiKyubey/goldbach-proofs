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

theorem grstep_215_1 : addGapBin18.loopR g_214 215 (1 + gpref_215_0.length) gseg_215_1 gr_215_0 = gr_215_1 := by decide +kernel
theorem gnonempty_215 : g_214.1.isEmpty = false := by decide
theorem gactive_215 : (1962 / 215 == 0 || ((bins18For 1 215).smallPrimes.isEmpty && bleInt (bins18For 1 215).restMassHi 0)) = false := by decide
theorem gsurv_215 : bleInt (bins18For 1 215).survLo18 0 = false := by decide
theorem gcoeffs_215 : (binElemCoeffs18 (bins18For 1 215) (1962 / 215)).tail = gpref_215_1 := by decide +kernel
theorem gfin_215 : (gr_215_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 215).survLo18, gr_215_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 215).survLo18) = g_215 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
