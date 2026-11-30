import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D123
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D124

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_146_2 : addGapBin18.loopR g_145 146 (1 + gpref_146_1.length) gseg_146_2 gr_146_1 = gr_146_2 := by decide +kernel
theorem gnonempty_146 : g_145.1.isEmpty = false := by decide
theorem gactive_146 : (1962 / 146 == 0 || ((bins18For 1 146).smallPrimes.isEmpty && bleInt (bins18For 1 146).restMassHi 0)) = false := by decide
theorem gsurv_146 : bleInt (bins18For 1 146).survLo18 0 = false := by decide
theorem gcoeffs_146 : (binElemCoeffs18 (bins18For 1 146) (1962 / 146)).tail = gpref_146_2 := by decide +kernel
theorem gfin_146 : (gr_146_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 146).survLo18, gr_146_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 146).survLo18) = g_146 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
