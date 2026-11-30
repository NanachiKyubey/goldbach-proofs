import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem grstep_58_1 : addGapBin18.loopR g_57 58 (1 + gpref_58_0.length) gseg_58_1 gr_58_0 = gr_58_1 := by decide +kernel
theorem gnonempty_58 : g_57.1.isEmpty = false := by decide
theorem gactive_58 : (982 / 58 == 0 || ((bins18For 8 58).smallPrimes.isEmpty && bleInt (bins18For 8 58).restMassHi 0)) = false := by decide
theorem gsurv_58 : bleInt (bins18For 8 58).survLo18 0 = false := by decide
theorem gcoeffs_58 : (binElemCoeffs18 (bins18For 8 58) (982 / 58)).tail = gpref_58_1 := by decide +kernel
theorem gfin_58 : (gr_58_1.1.map fun v => ceilDiv (v * S28) (bins18For 8 58).survLo18, gr_58_1.2.map fun v => ceilDiv (v * S28) (bins18For 8 58).survLo18) = g_58 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
