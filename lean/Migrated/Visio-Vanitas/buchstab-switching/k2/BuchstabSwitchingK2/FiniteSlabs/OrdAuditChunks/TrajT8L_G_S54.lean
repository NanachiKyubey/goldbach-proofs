import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem grstep_67_1 : addGapBin18.loopR g_66 67 (1 + gpref_67_0.length) gseg_67_1 gr_67_0 = gr_67_1 := by decide +kernel
theorem gnonempty_67 : g_66.1.isEmpty = false := by decide
theorem gactive_67 : (982 / 67 == 0 || ((bins18For 8 67).smallPrimes.isEmpty && bleInt (bins18For 8 67).restMassHi 0)) = false := by decide
theorem gsurv_67 : bleInt (bins18For 8 67).survLo18 0 = false := by decide
theorem gcoeffs_67 : (binElemCoeffs18 (bins18For 8 67) (982 / 67)).tail = gpref_67_1 := by decide +kernel
theorem gfin_67 : (gr_67_1.1.map fun v => ceilDiv (v * S28) (bins18For 8 67).survLo18, gr_67_1.2.map fun v => ceilDiv (v * S28) (bins18For 8 67).survLo18) = g_67 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
