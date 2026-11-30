import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D101

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_85_4 : addGapBin18.loopR g_84 85 (1 + gpref_85_3.length) gseg_85_4 gr_85_3 = gr_85_4 := by decide +kernel
theorem gnonempty_85 : g_84.1.isEmpty = false := by decide
theorem gactive_85 : (1962 / 85 == 0 || ((bins18For 1 85).smallPrimes.isEmpty && bleInt (bins18For 1 85).restMassHi 0)) = false := by decide
theorem gsurv_85 : bleInt (bins18For 1 85).survLo18 0 = false := by decide
theorem gcoeffs_85 : (binElemCoeffs18 (bins18For 1 85) (1962 / 85)).tail = gpref_85_4 := by decide +kernel
theorem gfin_85 : (gr_85_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 85).survLo18, gr_85_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 85).survLo18) = g_85 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
