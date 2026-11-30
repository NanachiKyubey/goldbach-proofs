import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D132

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_180_1 : addGapBin18.loopR g_179 180 (1 + gpref_180_0.length) gseg_180_1 gr_180_0 = gr_180_1 := by decide +kernel
theorem gnonempty_180 : g_179.1.isEmpty = false := by decide
theorem gactive_180 : (1962 / 180 == 0 || ((bins18For 1 180).smallPrimes.isEmpty && bleInt (bins18For 1 180).restMassHi 0)) = false := by decide
theorem gsurv_180 : bleInt (bins18For 1 180).survLo18 0 = false := by decide
theorem gcoeffs_180 : (binElemCoeffs18 (bins18For 1 180) (1962 / 180)).tail = gpref_180_1 := by decide +kernel
theorem gfin_180 : (gr_180_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 180).survLo18, gr_180_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 180).survLo18) = g_180 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
