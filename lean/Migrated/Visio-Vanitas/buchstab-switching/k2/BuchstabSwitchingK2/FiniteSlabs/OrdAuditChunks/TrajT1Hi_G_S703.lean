import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D59
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D61
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D60

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_30_13 : addGapBin18.loopR g_29 30 (1 + gpref_30_12.length) gseg_30_13 gr_30_12 = gr_30_13 := by decide +kernel
theorem gnonempty_30 : g_29.1.isEmpty = false := by decide
theorem gactive_30 : (1962 / 30 == 0 || ((bins18For 1 30).smallPrimes.isEmpty && bleInt (bins18For 1 30).restMassHi 0)) = false := by decide
theorem gsurv_30 : bleInt (bins18For 1 30).survLo18 0 = false := by decide
theorem gcoeffs_30 : (binElemCoeffs18 (bins18For 1 30) (1962 / 30)).tail = gpref_30_13 := by decide +kernel
theorem gfin_30 : (gr_30_13.1.map fun v => ceilDiv (v * S28) (bins18For 1 30).survLo18, gr_30_13.2.map fun v => ceilDiv (v * S28) (bins18For 1 30).survLo18) = g_30 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
