import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D96
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D97

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_76_5 : addGapBin18.loopR g_75 76 (1 + gpref_76_4.length) gseg_76_5 gr_76_4 = gr_76_5 := by decide +kernel
theorem gnonempty_76 : g_75.1.isEmpty = false := by decide
theorem gactive_76 : (1962 / 76 == 0 || ((bins18For 1 76).smallPrimes.isEmpty && bleInt (bins18For 1 76).restMassHi 0)) = false := by decide
theorem gsurv_76 : bleInt (bins18For 1 76).survLo18 0 = false := by decide
theorem gcoeffs_76 : (binElemCoeffs18 (bins18For 1 76) (1962 / 76)).tail = gpref_76_5 := by decide +kernel
theorem gfin_76 : (gr_76_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 76).survLo18, gr_76_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 76).survLo18) = g_76 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
