import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D127

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_160_1 : addGapBin18.loopR g_159 160 (1 + gpref_160_0.length) gseg_160_1 gr_160_0 = gr_160_1 := by decide +kernel
theorem gnonempty_160 : g_159.1.isEmpty = false := by decide
theorem gactive_160 : (1962 / 160 == 0 || ((bins18For 1 160).smallPrimes.isEmpty && bleInt (bins18For 1 160).restMassHi 0)) = false := by decide
theorem gsurv_160 : bleInt (bins18For 1 160).survLo18 0 = false := by decide
theorem gcoeffs_160 : (binElemCoeffs18 (bins18For 1 160) (1962 / 160)).tail = gpref_160_1 := by decide +kernel
theorem gfin_160 : (gr_160_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 160).survLo18, gr_160_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 160).survLo18) = g_160 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
