import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D127
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D128

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_162_1 : addGapBin18.loopR g_161 162 (1 + gpref_162_0.length) gseg_162_1 gr_162_0 = gr_162_1 := by decide +kernel
theorem gnonempty_162 : g_161.1.isEmpty = false := by decide
theorem gactive_162 : (1962 / 162 == 0 || ((bins18For 1 162).smallPrimes.isEmpty && bleInt (bins18For 1 162).restMassHi 0)) = false := by decide
theorem gsurv_162 : bleInt (bins18For 1 162).survLo18 0 = false := by decide
theorem gcoeffs_162 : (binElemCoeffs18 (bins18For 1 162) (1962 / 162)).tail = gpref_162_1 := by decide +kernel
theorem gfin_162 : (gr_162_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 162).survLo18, gr_162_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 162).survLo18) = g_162 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
