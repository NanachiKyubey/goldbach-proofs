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

theorem grstep_175_1 : addGapBin18.loopR g_174 175 (1 + gpref_175_0.length) gseg_175_1 gr_175_0 = gr_175_1 := by decide +kernel
theorem gnonempty_175 : g_174.1.isEmpty = false := by decide
theorem gactive_175 : (1962 / 175 == 0 || ((bins18For 1 175).smallPrimes.isEmpty && bleInt (bins18For 1 175).restMassHi 0)) = false := by decide
theorem gsurv_175 : bleInt (bins18For 1 175).survLo18 0 = false := by decide
theorem gcoeffs_175 : (binElemCoeffs18 (bins18For 1 175) (1962 / 175)).tail = gpref_175_1 := by decide +kernel
theorem gfin_175 : (gr_175_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 175).survLo18, gr_175_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 175).survLo18) = g_175 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
