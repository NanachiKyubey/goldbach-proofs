import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D115

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_121_2 : addGapBin18.loopR g_120 121 (1 + gpref_121_1.length) gseg_121_2 gr_121_1 = gr_121_2 := by decide +kernel
theorem gnonempty_121 : g_120.1.isEmpty = false := by decide
theorem gactive_121 : (1962 / 121 == 0 || ((bins18For 1 121).smallPrimes.isEmpty && bleInt (bins18For 1 121).restMassHi 0)) = false := by decide
theorem gsurv_121 : bleInt (bins18For 1 121).survLo18 0 = false := by decide
theorem gcoeffs_121 : (binElemCoeffs18 (bins18For 1 121) (1962 / 121)).tail = gpref_121_2 := by decide +kernel
theorem gfin_121 : (gr_121_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 121).survLo18, gr_121_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 121).survLo18) = g_121 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
