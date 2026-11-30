import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_10_8 : addGapBin18.loopR g_9 10 (1 + gpref_10_7.length) gseg_10_8 gr_10_7 = gr_10_8 := by decide +kernel
theorem gnonempty_10 : g_9.1.isEmpty = false := by decide
theorem gactive_10 : (919 / 10 == 0 || ((bins18For 1 10).smallPrimes.isEmpty && bleInt (bins18For 1 10).restMassHi 0)) = false := by decide
theorem gsurv_10 : bleInt (bins18For 1 10).survLo18 0 = false := by decide
theorem gcoeffs_10 : (binElemCoeffs18 (bins18For 1 10) (919 / 10)).tail = gpref_10_8 := by decide +kernel
theorem gfin_10 : (gr_10_8.1.map fun v => ceilDiv (v * S28) (bins18For 1 10).survLo18, gr_10_8.2.map fun v => ceilDiv (v * S28) (bins18For 1 10).survLo18) = g_10 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
