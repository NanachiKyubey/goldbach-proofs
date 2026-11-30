import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D100

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_83_4 : addGapBin18.loopR g_82 83 (1 + gpref_83_3.length) gseg_83_4 gr_83_3 = gr_83_4 := by decide +kernel
theorem gnonempty_83 : g_82.1.isEmpty = false := by decide
theorem gactive_83 : (1962 / 83 == 0 || ((bins18For 1 83).smallPrimes.isEmpty && bleInt (bins18For 1 83).restMassHi 0)) = false := by decide
theorem gsurv_83 : bleInt (bins18For 1 83).survLo18 0 = false := by decide
theorem gcoeffs_83 : (binElemCoeffs18 (bins18For 1 83) (1962 / 83)).tail = gpref_83_4 := by decide +kernel
theorem gfin_83 : (gr_83_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 83).survLo18, gr_83_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 83).survLo18) = g_83 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
