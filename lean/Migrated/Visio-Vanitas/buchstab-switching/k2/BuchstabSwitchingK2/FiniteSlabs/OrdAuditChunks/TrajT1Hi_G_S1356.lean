import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D125

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_152_1 : addGapBin18.loopR g_151 152 (1 + gpref_152_0.length) gseg_152_1 gr_152_0 = gr_152_1 := by decide +kernel
theorem gnonempty_152 : g_151.1.isEmpty = false := by decide
theorem gactive_152 : (1962 / 152 == 0 || ((bins18For 1 152).smallPrimes.isEmpty && bleInt (bins18For 1 152).restMassHi 0)) = false := by decide
theorem gsurv_152 : bleInt (bins18For 1 152).survLo18 0 = false := by decide
theorem gcoeffs_152 : (binElemCoeffs18 (bins18For 1 152) (1962 / 152)).tail = gpref_152_1 := by decide +kernel
theorem gfin_152 : (gr_152_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 152).survLo18, gr_152_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 152).survLo18) = g_152 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
