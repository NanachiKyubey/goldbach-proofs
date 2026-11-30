import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D110

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_106_2 : addGapBin18.loopR g_105 106 (1 + gpref_106_1.length) gseg_106_2 gr_106_1 = gr_106_2 := by decide +kernel
theorem gnonempty_106 : g_105.1.isEmpty = false := by decide
theorem gactive_106 : (1962 / 106 == 0 || ((bins18For 1 106).smallPrimes.isEmpty && bleInt (bins18For 1 106).restMassHi 0)) = false := by decide
theorem gsurv_106 : bleInt (bins18For 1 106).survLo18 0 = false := by decide
theorem gcoeffs_106 : (binElemCoeffs18 (bins18For 1 106) (1962 / 106)).tail = gpref_106_2 := by decide +kernel
theorem gfin_106 : (gr_106_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 106).survLo18, gr_106_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 106).survLo18) = g_106 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
