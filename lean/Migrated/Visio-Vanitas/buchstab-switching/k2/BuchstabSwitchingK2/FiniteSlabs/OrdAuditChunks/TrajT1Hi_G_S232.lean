import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D16
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D20

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_10_44 : addGapBin18.loopR g_9 10 (1 + gpref_10_43.length) gseg_10_44 gr_10_43 = gr_10_44 := by decide +kernel
theorem gnonempty_10 : g_9.1.isEmpty = false := by decide
theorem gactive_10 : (1962 / 10 == 0 || ((bins18For 1 10).smallPrimes.isEmpty && bleInt (bins18For 1 10).restMassHi 0)) = false := by decide
theorem gsurv_10 : bleInt (bins18For 1 10).survLo18 0 = false := by decide
theorem gcoeffs_10 : (binElemCoeffs18 (bins18For 1 10) (1962 / 10)).tail = gpref_10_44 := by decide +kernel
theorem gfin_10 : (gr_10_44.1.map fun v => ceilDiv (v * S28) (bins18For 1 10).survLo18, gr_10_44.2.map fun v => ceilDiv (v * S28) (bins18For 1 10).survLo18) = g_10 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
