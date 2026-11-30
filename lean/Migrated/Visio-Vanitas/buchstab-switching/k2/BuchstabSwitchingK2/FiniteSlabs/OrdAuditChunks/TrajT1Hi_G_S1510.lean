import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D144

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_229_1 : addGapBin18.loopR g_228 229 (1 + gpref_229_0.length) gseg_229_1 gr_229_0 = gr_229_1 := by decide +kernel
theorem gnonempty_229 : g_228.1.isEmpty = false := by decide
theorem gactive_229 : (1962 / 229 == 0 || ((bins18For 1 229).smallPrimes.isEmpty && bleInt (bins18For 1 229).restMassHi 0)) = false := by decide
theorem gsurv_229 : bleInt (bins18For 1 229).survLo18 0 = false := by decide
theorem gcoeffs_229 : (binElemCoeffs18 (bins18For 1 229) (1962 / 229)).tail = gpref_229_1 := by decide +kernel
theorem gfin_229 : (gr_229_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 229).survLo18, gr_229_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 229).survLo18) = g_229 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
