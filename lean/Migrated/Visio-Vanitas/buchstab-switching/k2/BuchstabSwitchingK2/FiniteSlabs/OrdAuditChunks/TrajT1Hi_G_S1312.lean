import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D120

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_136_2 : addGapBin18.loopR g_135 136 (1 + gpref_136_1.length) gseg_136_2 gr_136_1 = gr_136_2 := by decide +kernel
theorem gnonempty_136 : g_135.1.isEmpty = false := by decide
theorem gactive_136 : (1962 / 136 == 0 || ((bins18For 1 136).smallPrimes.isEmpty && bleInt (bins18For 1 136).restMassHi 0)) = false := by decide
theorem gsurv_136 : bleInt (bins18For 1 136).survLo18 0 = false := by decide
theorem gcoeffs_136 : (binElemCoeffs18 (bins18For 1 136) (1962 / 136)).tail = gpref_136_2 := by decide +kernel
theorem gfin_136 : (gr_136_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 136).survLo18, gr_136_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 136).survLo18) = g_136 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
