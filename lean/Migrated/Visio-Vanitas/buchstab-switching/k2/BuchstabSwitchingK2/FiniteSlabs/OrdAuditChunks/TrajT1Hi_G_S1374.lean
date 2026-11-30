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

theorem grstep_161_1 : addGapBin18.loopR g_160 161 (1 + gpref_161_0.length) gseg_161_1 gr_161_0 = gr_161_1 := by decide +kernel
theorem gnonempty_161 : g_160.1.isEmpty = false := by decide
theorem gactive_161 : (1962 / 161 == 0 || ((bins18For 1 161).smallPrimes.isEmpty && bleInt (bins18For 1 161).restMassHi 0)) = false := by decide
theorem gsurv_161 : bleInt (bins18For 1 161).survLo18 0 = false := by decide
theorem gcoeffs_161 : (binElemCoeffs18 (bins18For 1 161) (1962 / 161)).tail = gpref_161_1 := by decide +kernel
theorem gfin_161 : (gr_161_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 161).survLo18, gr_161_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 161).survLo18) = g_161 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
