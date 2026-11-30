import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D137

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_200_1 : addGapBin18.loopR g_199 200 (1 + gpref_200_0.length) gseg_200_1 gr_200_0 = gr_200_1 := by decide +kernel
theorem gnonempty_200 : g_199.1.isEmpty = false := by decide
theorem gactive_200 : (1962 / 200 == 0 || ((bins18For 1 200).smallPrimes.isEmpty && bleInt (bins18For 1 200).restMassHi 0)) = false := by decide
theorem gsurv_200 : bleInt (bins18For 1 200).survLo18 0 = false := by decide
theorem gcoeffs_200 : (binElemCoeffs18 (bins18For 1 200) (1962 / 200)).tail = gpref_200_1 := by decide +kernel
theorem gfin_200 : (gr_200_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 200).survLo18, gr_200_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 200).survLo18) = g_200 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
