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

theorem grstep_184_1 : addGapBin18.loopR g_183 184 (1 + gpref_184_0.length) gseg_184_1 gr_184_0 = gr_184_1 := by decide +kernel
theorem gnonempty_184 : g_183.1.isEmpty = false := by decide
theorem gactive_184 : (1962 / 184 == 0 || ((bins18For 1 184).smallPrimes.isEmpty && bleInt (bins18For 1 184).restMassHi 0)) = false := by decide
theorem gsurv_184 : bleInt (bins18For 1 184).survLo18 0 = false := by decide
theorem gcoeffs_184 : (binElemCoeffs18 (bins18For 1 184) (1962 / 184)).tail = gpref_184_1 := by decide +kernel
theorem gfin_184 : (gr_184_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 184).survLo18, gr_184_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 184).survLo18) = g_184 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
