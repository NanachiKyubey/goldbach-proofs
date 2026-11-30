import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D86
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D87

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_59_6 : addGapBin18.loopR g_58 59 (1 + gpref_59_5.length) gseg_59_6 gr_59_5 = gr_59_6 := by decide +kernel
theorem gnonempty_59 : g_58.1.isEmpty = false := by decide
theorem gactive_59 : (1962 / 59 == 0 || ((bins18For 1 59).smallPrimes.isEmpty && bleInt (bins18For 1 59).restMassHi 0)) = false := by decide
theorem gsurv_59 : bleInt (bins18For 1 59).survLo18 0 = false := by decide
theorem gcoeffs_59 : (binElemCoeffs18 (bins18For 1 59) (1962 / 59)).tail = gpref_59_6 := by decide +kernel
theorem gfin_59 : (gr_59_6.1.map fun v => ceilDiv (v * S28) (bins18For 1 59).survLo18, gr_59_6.2.map fun v => ceilDiv (v * S28) (bins18For 1 59).survLo18) = g_59 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
