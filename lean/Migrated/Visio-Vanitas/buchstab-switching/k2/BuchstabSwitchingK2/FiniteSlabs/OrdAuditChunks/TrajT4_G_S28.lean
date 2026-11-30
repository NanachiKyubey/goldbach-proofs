import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_32_1 : addGapBin18.loopR g_31 32 (1 + gpref_32_0.length) gseg_32_1 gr_32_0 = gr_32_1 := by decide +kernel
theorem gnonempty_32 : g_31.1.isEmpty = false := by decide
theorem gactive_32 : (745 / 32 == 0 || ((bins18For 4 32).smallPrimes.isEmpty && bleInt (bins18For 4 32).restMassHi 0)) = false := by decide
theorem gsurv_32 : bleInt (bins18For 4 32).survLo18 0 = false := by decide
theorem gcoeffs_32 : (binElemCoeffs18 (bins18For 4 32) (745 / 32)).tail = gpref_32_1 := by decide +kernel
theorem gfin_32 : (gr_32_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 32).survLo18, gr_32_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 32).survLo18) = g_32 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
