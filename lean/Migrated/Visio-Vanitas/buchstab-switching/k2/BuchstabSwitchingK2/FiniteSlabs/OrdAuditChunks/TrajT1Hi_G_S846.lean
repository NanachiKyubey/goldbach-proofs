import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D73
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D74

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_42_9 : addGapBin18.loopR g_41 42 (1 + gpref_42_8.length) gseg_42_9 gr_42_8 = gr_42_9 := by decide +kernel
theorem gnonempty_42 : g_41.1.isEmpty = false := by decide
theorem gactive_42 : (1962 / 42 == 0 || ((bins18For 1 42).smallPrimes.isEmpty && bleInt (bins18For 1 42).restMassHi 0)) = false := by decide
theorem gsurv_42 : bleInt (bins18For 1 42).survLo18 0 = false := by decide
theorem gcoeffs_42 : (binElemCoeffs18 (bins18For 1 42) (1962 / 42)).tail = gpref_42_9 := by decide +kernel
theorem gfin_42 : (gr_42_9.1.map fun v => ceilDiv (v * S28) (bins18For 1 42).survLo18, gr_42_9.2.map fun v => ceilDiv (v * S28) (bins18For 1 42).survLo18) = g_42 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
