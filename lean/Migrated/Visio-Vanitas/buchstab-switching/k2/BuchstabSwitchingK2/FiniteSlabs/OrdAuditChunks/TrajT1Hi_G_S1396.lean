import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D130

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_172_1 : addGapBin18.loopR g_171 172 (1 + gpref_172_0.length) gseg_172_1 gr_172_0 = gr_172_1 := by decide +kernel
theorem gnonempty_172 : g_171.1.isEmpty = false := by decide
theorem gactive_172 : (1962 / 172 == 0 || ((bins18For 1 172).smallPrimes.isEmpty && bleInt (bins18For 1 172).restMassHi 0)) = false := by decide
theorem gsurv_172 : bleInt (bins18For 1 172).survLo18 0 = false := by decide
theorem gcoeffs_172 : (binElemCoeffs18 (bins18For 1 172) (1962 / 172)).tail = gpref_172_1 := by decide +kernel
theorem gfin_172 : (gr_172_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 172).survLo18, gr_172_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 172).survLo18) = g_172 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
