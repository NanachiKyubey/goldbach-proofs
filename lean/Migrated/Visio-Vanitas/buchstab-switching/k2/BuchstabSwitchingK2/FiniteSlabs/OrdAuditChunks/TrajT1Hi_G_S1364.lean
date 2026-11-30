import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D126

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_156_1 : addGapBin18.loopR g_155 156 (1 + gpref_156_0.length) gseg_156_1 gr_156_0 = gr_156_1 := by decide +kernel
theorem gnonempty_156 : g_155.1.isEmpty = false := by decide
theorem gactive_156 : (1962 / 156 == 0 || ((bins18For 1 156).smallPrimes.isEmpty && bleInt (bins18For 1 156).restMassHi 0)) = false := by decide
theorem gsurv_156 : bleInt (bins18For 1 156).survLo18 0 = false := by decide
theorem gcoeffs_156 : (binElemCoeffs18 (bins18For 1 156) (1962 / 156)).tail = gpref_156_1 := by decide +kernel
theorem gfin_156 : (gr_156_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 156).survLo18, gr_156_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 156).survLo18) = g_156 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
