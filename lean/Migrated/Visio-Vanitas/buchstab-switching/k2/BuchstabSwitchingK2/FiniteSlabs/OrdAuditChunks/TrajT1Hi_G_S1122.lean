import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D99
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D100

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_82_4 : addGapBin18.loopR g_81 82 (1 + gpref_82_3.length) gseg_82_4 gr_82_3 = gr_82_4 := by decide +kernel
theorem gnonempty_82 : g_81.1.isEmpty = false := by decide
theorem gactive_82 : (1962 / 82 == 0 || ((bins18For 1 82).smallPrimes.isEmpty && bleInt (bins18For 1 82).restMassHi 0)) = false := by decide
theorem gsurv_82 : bleInt (bins18For 1 82).survLo18 0 = false := by decide
theorem gcoeffs_82 : (binElemCoeffs18 (bins18For 1 82) (1962 / 82)).tail = gpref_82_4 := by decide +kernel
theorem gfin_82 : (gr_82_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 82).survLo18, gr_82_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 82).survLo18) = g_82 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
