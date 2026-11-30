import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D119

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_132_2 : addGapBin18.loopR g_131 132 (1 + gpref_132_1.length) gseg_132_2 gr_132_1 = gr_132_2 := by decide +kernel
theorem gnonempty_132 : g_131.1.isEmpty = false := by decide
theorem gactive_132 : (1962 / 132 == 0 || ((bins18For 1 132).smallPrimes.isEmpty && bleInt (bins18For 1 132).restMassHi 0)) = false := by decide
theorem gsurv_132 : bleInt (bins18For 1 132).survLo18 0 = false := by decide
theorem gcoeffs_132 : (binElemCoeffs18 (bins18For 1 132) (1962 / 132)).tail = gpref_132_2 := by decide +kernel
theorem gfin_132 : (gr_132_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 132).survLo18, gr_132_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 132).survLo18) = g_132 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
