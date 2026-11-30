import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D133

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_183_1 : addGapBin18.loopR g_182 183 (1 + gpref_183_0.length) gseg_183_1 gr_183_0 = gr_183_1 := by decide +kernel
theorem gnonempty_183 : g_182.1.isEmpty = false := by decide
theorem gactive_183 : (1962 / 183 == 0 || ((bins18For 1 183).smallPrimes.isEmpty && bleInt (bins18For 1 183).restMassHi 0)) = false := by decide
theorem gsurv_183 : bleInt (bins18For 1 183).survLo18 0 = false := by decide
theorem gcoeffs_183 : (binElemCoeffs18 (bins18For 1 183) (1962 / 183)).tail = gpref_183_1 := by decide +kernel
theorem gfin_183 : (gr_183_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 183).survLo18, gr_183_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 183).survLo18) = g_183 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
