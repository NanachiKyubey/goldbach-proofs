import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_64_1 : addGapBin18.loopR g_63 64 (1 + gpref_64_0.length) gseg_64_1 gr_64_0 = gr_64_1 := by decide +kernel
theorem gnonempty_64 : g_63.1.isEmpty = false := by decide
theorem gactive_64 : (961 / 64 == 0 || ((bins18For 2 64).smallPrimes.isEmpty && bleInt (bins18For 2 64).restMassHi 0)) = false := by decide
theorem gsurv_64 : bleInt (bins18For 2 64).survLo18 0 = false := by decide
theorem gcoeffs_64 : (binElemCoeffs18 (bins18For 2 64) (961 / 64)).tail = gpref_64_1 := by decide +kernel
theorem gfin_64 : (gr_64_1.1.map fun v => ceilDiv (v * S28) (bins18For 2 64).survLo18, gr_64_1.2.map fun v => ceilDiv (v * S28) (bins18For 2 64).survLo18) = g_64 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
