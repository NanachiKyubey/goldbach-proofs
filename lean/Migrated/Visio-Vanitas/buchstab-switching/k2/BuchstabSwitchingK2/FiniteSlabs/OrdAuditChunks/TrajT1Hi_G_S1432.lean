import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D134
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D135

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_190_1 : addGapBin18.loopR g_189 190 (1 + gpref_190_0.length) gseg_190_1 gr_190_0 = gr_190_1 := by decide +kernel
theorem gnonempty_190 : g_189.1.isEmpty = false := by decide
theorem gactive_190 : (1962 / 190 == 0 || ((bins18For 1 190).smallPrimes.isEmpty && bleInt (bins18For 1 190).restMassHi 0)) = false := by decide
theorem gsurv_190 : bleInt (bins18For 1 190).survLo18 0 = false := by decide
theorem gcoeffs_190 : (binElemCoeffs18 (bins18For 1 190) (1962 / 190)).tail = gpref_190_1 := by decide +kernel
theorem gfin_190 : (gr_190_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 190).survLo18, gr_190_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 190).survLo18) = g_190 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
