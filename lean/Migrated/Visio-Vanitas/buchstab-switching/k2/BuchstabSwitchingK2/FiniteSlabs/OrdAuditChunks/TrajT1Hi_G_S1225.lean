import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D110
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D111

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_107_2 : addGapBin18.loopR g_106 107 (1 + gpref_107_1.length) gseg_107_2 gr_107_1 = gr_107_2 := by decide +kernel
theorem gnonempty_107 : g_106.1.isEmpty = false := by decide
theorem gactive_107 : (1962 / 107 == 0 || ((bins18For 1 107).smallPrimes.isEmpty && bleInt (bins18For 1 107).restMassHi 0)) = false := by decide
theorem gsurv_107 : bleInt (bins18For 1 107).survLo18 0 = false := by decide
theorem gcoeffs_107 : (binElemCoeffs18 (bins18For 1 107) (1962 / 107)).tail = gpref_107_2 := by decide +kernel
theorem gfin_107 : (gr_107_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 107).survLo18, gr_107_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 107).survLo18) = g_107 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
