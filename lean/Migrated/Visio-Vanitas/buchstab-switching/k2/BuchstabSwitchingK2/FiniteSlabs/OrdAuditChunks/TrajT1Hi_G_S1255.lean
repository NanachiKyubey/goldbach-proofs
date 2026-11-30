import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D114

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_117_2 : addGapBin18.loopR g_116 117 (1 + gpref_117_1.length) gseg_117_2 gr_117_1 = gr_117_2 := by decide +kernel
theorem gnonempty_117 : g_116.1.isEmpty = false := by decide
theorem gactive_117 : (1962 / 117 == 0 || ((bins18For 1 117).smallPrimes.isEmpty && bleInt (bins18For 1 117).restMassHi 0)) = false := by decide
theorem gsurv_117 : bleInt (bins18For 1 117).survLo18 0 = false := by decide
theorem gcoeffs_117 : (binElemCoeffs18 (bins18For 1 117) (1962 / 117)).tail = gpref_117_2 := by decide +kernel
theorem gfin_117 : (gr_117_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 117).survLo18, gr_117_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 117).survLo18) = g_117 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
