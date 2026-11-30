import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D96

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_75_5 : addGapBin18.loopR g_74 75 (1 + gpref_75_4.length) gseg_75_5 gr_75_4 = gr_75_5 := by decide +kernel
theorem gnonempty_75 : g_74.1.isEmpty = false := by decide
theorem gactive_75 : (1962 / 75 == 0 || ((bins18For 1 75).smallPrimes.isEmpty && bleInt (bins18For 1 75).restMassHi 0)) = false := by decide
theorem gsurv_75 : bleInt (bins18For 1 75).survLo18 0 = false := by decide
theorem gcoeffs_75 : (binElemCoeffs18 (bins18For 1 75) (1962 / 75)).tail = gpref_75_5 := by decide +kernel
theorem gfin_75 : (gr_75_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 75).survLo18, gr_75_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 75).survLo18) = g_75 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
