import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D91
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D92

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_67_5 : addGapBin18.loopR g_66 67 (1 + gpref_67_4.length) gseg_67_5 gr_67_4 = gr_67_5 := by decide +kernel
theorem gnonempty_67 : g_66.1.isEmpty = false := by decide
theorem gactive_67 : (1962 / 67 == 0 || ((bins18For 1 67).smallPrimes.isEmpty && bleInt (bins18For 1 67).restMassHi 0)) = false := by decide
theorem gsurv_67 : bleInt (bins18For 1 67).survLo18 0 = false := by decide
theorem gcoeffs_67 : (binElemCoeffs18 (bins18For 1 67) (1962 / 67)).tail = gpref_67_5 := by decide +kernel
theorem gfin_67 : (gr_67_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 67).survLo18, gr_67_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 67).survLo18) = g_67 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
