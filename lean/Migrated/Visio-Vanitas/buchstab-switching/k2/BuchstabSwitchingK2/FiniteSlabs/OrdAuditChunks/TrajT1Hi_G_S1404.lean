import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D131

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_176_1 : addGapBin18.loopR g_175 176 (1 + gpref_176_0.length) gseg_176_1 gr_176_0 = gr_176_1 := by decide +kernel
theorem gnonempty_176 : g_175.1.isEmpty = false := by decide
theorem gactive_176 : (1962 / 176 == 0 || ((bins18For 1 176).smallPrimes.isEmpty && bleInt (bins18For 1 176).restMassHi 0)) = false := by decide
theorem gsurv_176 : bleInt (bins18For 1 176).survLo18 0 = false := by decide
theorem gcoeffs_176 : (binElemCoeffs18 (bins18For 1 176) (1962 / 176)).tail = gpref_176_1 := by decide +kernel
theorem gfin_176 : (gr_176_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 176).survLo18, gr_176_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 176).survLo18) = g_176 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
