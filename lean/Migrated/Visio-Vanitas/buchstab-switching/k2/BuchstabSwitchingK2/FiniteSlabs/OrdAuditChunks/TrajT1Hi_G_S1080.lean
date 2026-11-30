import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D95
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D96

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_74_5 : addGapBin18.loopR g_73 74 (1 + gpref_74_4.length) gseg_74_5 gr_74_4 = gr_74_5 := by decide +kernel
theorem gnonempty_74 : g_73.1.isEmpty = false := by decide
theorem gactive_74 : (1962 / 74 == 0 || ((bins18For 1 74).smallPrimes.isEmpty && bleInt (bins18For 1 74).restMassHi 0)) = false := by decide
theorem gsurv_74 : bleInt (bins18For 1 74).survLo18 0 = false := by decide
theorem gcoeffs_74 : (binElemCoeffs18 (bins18For 1 74) (1962 / 74)).tail = gpref_74_5 := by decide +kernel
theorem gfin_74 : (gr_74_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 74).survLo18, gr_74_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 74).survLo18) = g_74 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
