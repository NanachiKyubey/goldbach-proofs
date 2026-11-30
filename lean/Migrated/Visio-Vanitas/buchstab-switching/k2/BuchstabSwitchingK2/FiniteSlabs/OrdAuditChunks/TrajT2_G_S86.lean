import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_25_3 : addGapBin18.loopR g_24 25 (1 + gpref_25_2.length) gseg_25_3 gr_25_2 = gr_25_3 := by decide +kernel
theorem gnonempty_25 : g_24.1.isEmpty = false := by decide
theorem gactive_25 : (961 / 25 == 0 || ((bins18For 2 25).smallPrimes.isEmpty && bleInt (bins18For 2 25).restMassHi 0)) = false := by decide
theorem gsurv_25 : bleInt (bins18For 2 25).survLo18 0 = false := by decide
theorem gcoeffs_25 : (binElemCoeffs18 (bins18For 2 25) (961 / 25)).tail = gpref_25_3 := by decide +kernel
theorem gfin_25 : (gr_25_3.1.map fun v => ceilDiv (v * S28) (bins18For 2 25).survLo18, gr_25_3.2.map fun v => ceilDiv (v * S28) (bins18For 2 25).survLo18) = g_25 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
