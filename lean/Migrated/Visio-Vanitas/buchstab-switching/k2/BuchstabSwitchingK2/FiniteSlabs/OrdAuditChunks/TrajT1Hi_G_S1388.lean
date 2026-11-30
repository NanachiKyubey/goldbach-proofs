import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D129

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_168_1 : addGapBin18.loopR g_167 168 (1 + gpref_168_0.length) gseg_168_1 gr_168_0 = gr_168_1 := by decide +kernel
theorem gnonempty_168 : g_167.1.isEmpty = false := by decide
theorem gactive_168 : (1962 / 168 == 0 || ((bins18For 1 168).smallPrimes.isEmpty && bleInt (bins18For 1 168).restMassHi 0)) = false := by decide
theorem gsurv_168 : bleInt (bins18For 1 168).survLo18 0 = false := by decide
theorem gcoeffs_168 : (binElemCoeffs18 (bins18For 1 168) (1962 / 168)).tail = gpref_168_1 := by decide +kernel
theorem gfin_168 : (gr_168_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 168).survLo18, gr_168_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 168).survLo18) = g_168 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
