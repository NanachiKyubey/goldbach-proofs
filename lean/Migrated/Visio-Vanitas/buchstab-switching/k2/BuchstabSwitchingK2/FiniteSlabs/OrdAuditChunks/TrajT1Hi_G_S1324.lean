import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D121
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D122

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_140_2 : addGapBin18.loopR g_139 140 (1 + gpref_140_1.length) gseg_140_2 gr_140_1 = gr_140_2 := by decide +kernel
theorem gnonempty_140 : g_139.1.isEmpty = false := by decide
theorem gactive_140 : (1962 / 140 == 0 || ((bins18For 1 140).smallPrimes.isEmpty && bleInt (bins18For 1 140).restMassHi 0)) = false := by decide
theorem gsurv_140 : bleInt (bins18For 1 140).survLo18 0 = false := by decide
theorem gcoeffs_140 : (binElemCoeffs18 (bins18For 1 140) (1962 / 140)).tail = gpref_140_2 := by decide +kernel
theorem gfin_140 : (gr_140_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 140).survLo18, gr_140_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 140).survLo18) = g_140 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
