import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_9_49 : addGapBin18.loopR g_8 9 (1 + gpref_9_48.length) gseg_9_49 gr_9_48 = gr_9_49 := by decide +kernel
theorem gnonempty_9 : g_8.1.isEmpty = false := by decide
theorem gactive_9 : (1962 / 9 == 0 || ((bins18For 1 9).smallPrimes.isEmpty && bleInt (bins18For 1 9).restMassHi 0)) = false := by decide
theorem gsurv_9 : bleInt (bins18For 1 9).survLo18 0 = false := by decide
theorem gcoeffs_9 : (binElemCoeffs18 (bins18For 1 9) (1962 / 9)).tail = gpref_9_49 := by decide +kernel
theorem gfin_9 : (gr_9_49.1.map fun v => ceilDiv (v * S28) (bins18For 1 9).survLo18, gr_9_49.2.map fun v => ceilDiv (v * S28) (bins18For 1 9).survLo18) = g_9 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
