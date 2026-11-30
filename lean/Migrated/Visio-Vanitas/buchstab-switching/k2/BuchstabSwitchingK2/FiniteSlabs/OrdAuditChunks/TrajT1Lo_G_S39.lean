import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_8_10 : addGapBin18.loopR g_7 8 (1 + gpref_8_9.length) gseg_8_10 gr_8_9 = gr_8_10 := by decide +kernel
theorem gnonempty_8 : g_7.1.isEmpty = false := by decide
theorem gactive_8 : (919 / 8 == 0 || ((bins18For 1 8).smallPrimes.isEmpty && bleInt (bins18For 1 8).restMassHi 0)) = false := by decide
theorem gsurv_8 : bleInt (bins18For 1 8).survLo18 0 = false := by decide
theorem gcoeffs_8 : (binElemCoeffs18 (bins18For 1 8) (919 / 8)).tail = gpref_8_10 := by decide +kernel
theorem gfin_8 : (gr_8_10.1.map fun v => ceilDiv (v * S28) (bins18For 1 8).survLo18, gr_8_10.2.map fun v => ceilDiv (v * S28) (bins18For 1 8).survLo18) = g_8 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
