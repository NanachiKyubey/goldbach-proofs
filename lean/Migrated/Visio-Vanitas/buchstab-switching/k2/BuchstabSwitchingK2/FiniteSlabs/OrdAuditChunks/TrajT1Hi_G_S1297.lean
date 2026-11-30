import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D118
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D119

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_131_2 : addGapBin18.loopR g_130 131 (1 + gpref_131_1.length) gseg_131_2 gr_131_1 = gr_131_2 := by decide +kernel
theorem gnonempty_131 : g_130.1.isEmpty = false := by decide
theorem gactive_131 : (1962 / 131 == 0 || ((bins18For 1 131).smallPrimes.isEmpty && bleInt (bins18For 1 131).restMassHi 0)) = false := by decide
theorem gsurv_131 : bleInt (bins18For 1 131).survLo18 0 = false := by decide
theorem gcoeffs_131 : (binElemCoeffs18 (bins18For 1 131) (1962 / 131)).tail = gpref_131_2 := by decide +kernel
theorem gfin_131 : (gr_131_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 131).survLo18, gr_131_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 131).survLo18) = g_131 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
