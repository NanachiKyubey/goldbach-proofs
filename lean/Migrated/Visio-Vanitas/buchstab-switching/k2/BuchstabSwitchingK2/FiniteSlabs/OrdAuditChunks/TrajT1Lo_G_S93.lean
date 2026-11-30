import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_15_5 : addGapBin18.loopR g_14 15 (1 + gpref_15_4.length) gseg_15_5 gr_15_4 = gr_15_5 := by decide +kernel
theorem gnonempty_15 : g_14.1.isEmpty = false := by decide
theorem gactive_15 : (919 / 15 == 0 || ((bins18For 1 15).smallPrimes.isEmpty && bleInt (bins18For 1 15).restMassHi 0)) = false := by decide
theorem gsurv_15 : bleInt (bins18For 1 15).survLo18 0 = false := by decide
theorem gcoeffs_15 : (binElemCoeffs18 (bins18For 1 15) (919 / 15)).tail = gpref_15_5 := by decide +kernel
theorem gfin_15 : (gr_15_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 15).survLo18, gr_15_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 15).survLo18) = g_15 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
