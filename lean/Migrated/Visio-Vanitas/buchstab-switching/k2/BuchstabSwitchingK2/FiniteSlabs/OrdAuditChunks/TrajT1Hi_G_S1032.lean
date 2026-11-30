import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D90
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D91

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_66_5 : addGapBin18.loopR g_65 66 (1 + gpref_66_4.length) gseg_66_5 gr_66_4 = gr_66_5 := by decide +kernel
theorem gnonempty_66 : g_65.1.isEmpty = false := by decide
theorem gactive_66 : (1962 / 66 == 0 || ((bins18For 1 66).smallPrimes.isEmpty && bleInt (bins18For 1 66).restMassHi 0)) = false := by decide
theorem gsurv_66 : bleInt (bins18For 1 66).survLo18 0 = false := by decide
theorem gcoeffs_66 : (binElemCoeffs18 (bins18For 1 66) (1962 / 66)).tail = gpref_66_5 := by decide +kernel
theorem gfin_66 : (gr_66_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 66).survLo18, gr_66_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 66).survLo18) = g_66 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
