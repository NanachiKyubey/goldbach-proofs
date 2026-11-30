import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D111
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D112

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_110_2 : addGapBin18.loopR g_109 110 (1 + gpref_110_1.length) gseg_110_2 gr_110_1 = gr_110_2 := by decide +kernel
theorem gnonempty_110 : g_109.1.isEmpty = false := by decide
theorem gactive_110 : (1962 / 110 == 0 || ((bins18For 1 110).smallPrimes.isEmpty && bleInt (bins18For 1 110).restMassHi 0)) = false := by decide
theorem gsurv_110 : bleInt (bins18For 1 110).survLo18 0 = false := by decide
theorem gcoeffs_110 : (binElemCoeffs18 (bins18For 1 110) (1962 / 110)).tail = gpref_110_2 := by decide +kernel
theorem gfin_110 : (gr_110_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 110).survLo18, gr_110_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 110).survLo18) = g_110 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
