import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D132
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D133

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_182_1 : addGapBin18.loopR g_181 182 (1 + gpref_182_0.length) gseg_182_1 gr_182_0 = gr_182_1 := by decide +kernel
theorem gnonempty_182 : g_181.1.isEmpty = false := by decide
theorem gactive_182 : (1962 / 182 == 0 || ((bins18For 1 182).smallPrimes.isEmpty && bleInt (bins18For 1 182).restMassHi 0)) = false := by decide
theorem gsurv_182 : bleInt (bins18For 1 182).survLo18 0 = false := by decide
theorem gcoeffs_182 : (binElemCoeffs18 (bins18For 1 182) (1962 / 182)).tail = gpref_182_1 := by decide +kernel
theorem gfin_182 : (gr_182_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 182).survLo18, gr_182_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 182).survLo18) = g_182 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
